import HalfFinite
import HalfTail
import HalfLower
import Shuffle03
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 3200000
open Equiv
theorem twice {p : ℕ} (hp : p.Prime) (h : 128 ≤ p) :
    observed (2*p-1) < expected (2*p-1) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [show 2*q.succ-1=M q by unfold M;omega]
  have he : (M q:ℝ) - 1 = 2*(q:ℝ) := by unfold M; push_cast;ring
  unfold expected
  rw [he]
  exact large_twice_prime hp (by omega)


theorem classification {n : ℕ} (hn : 4 ≤ n) : verdict n := by
  by_cases h : small n
  · exact earlyOK hn (.inl h)
  have big : 145≤n := by unfold small at h;omega
  by_cases r : rev n
  · by_cases b : n<256
    · exact earlyOK hn (.inr ⟨r,b⟩)
    rw [verdict,ite_eq_left r]
    obtain ⟨_,d,p⟩ := r
    have a := twice p (by omega)
    rwa [show 2*(n/2)=n by omega] at a
  rw [verdict,ite_eq_right r]
  apply goodSign big
  rcases lt_or_ge n 1000000 with a|a
  · exact midGood big a h r
  · exact tailGood a r

lemma expected_pos {m : ℕ} (hm : 2 ≤ m) : 0 < expected m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have a : 0 < (m:ℝ)-1 := by linarith
  rw [expected,edges_eq]
  exact mul_pos (div_pos (pairPos hm kp) (by positivity)) (div_pos (by rw [cross_eq];exact pairPos hm (fun _ _ => mul_pos (kp _ _) (kp _ _))) a)

def ratio (n : ℕ) := observed (n-1) / expected (n-1)

theorem threeHalves {n : ℕ} (hn : 4 ≤ n) :
    (ratio n < 1 ↔ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ n = 2*p) ∧
    (1 < ratio n ↔ ¬rev n) := by
  have e : rev n ↔ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ n = 2*p := by
    constructor
    · rintro ⟨b,d,p⟩
      exact ⟨n/2,p,by omega,by omega⟩
    · rintro ⟨p,h,b,rfl⟩
      exact ⟨by omega,by omega,by simpa using h⟩
  have p := expected_pos (show 2≤n-1 by omega)
  rw [← e,ratio,div_lt_one p,one_lt_div p]
  have r := classification hn
  by_cases s : rev n
  · simp [verdict,s] at r
    simp [s,r,not_lt.mpr r.le]
  · simp [verdict,s] at r
    simp [s,r,not_lt.mpr r.le]
#print axioms threeHalves

def shuffleQ (m : ℕ) := shuffled (m:=m) (fun i j => kernel s i j) (fun i j => V m i * V m j)
theorem averageQ {m : ℕ} (hm : 2 ≤ m) :
    (∑ p, shuffleQ m p) / Fintype.card (Perm (Fin m)) = expected m := by
  unfold shuffleQ expected
  rw [uniform hm,edges_eq,cross_eq,← Study03.bridge,← Study03.bridge]
theorem identityQ (m : ℕ) : shuffleQ m 1 = observed m := by
  rw [observed_eq,← Study03.bridge]
  unfold shuffleQ shuffled Study03.total
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i=j <;> simp [Study03.off,h,mul_assoc]
#print axioms averageQ

end Halves
