import Mass03
import Witness03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def Good (n : ℕ) := 4*((ell n:ℝ)*massV n)^2 < (mult n:ℝ)*((n:ℝ)-2)
lemma partB {n : ℕ} (hn : 145 ≤ n) : 2 ≤ part n ∧ part n ≤ n := by
  unfold part;split <;> unfold special at * <;> omega
lemma ellB {n : ℕ} (hn : 145 ≤ n) : 2 ≤ ell n := by
  have := partB hn
  exact (Nat.minFac_prime (by omega : part n ≠ 1)).two_le
lemma ellFour {n : ℕ} (hn : 145 ≤ n) (h : n%4=0) : ell n = 2 := by
  have a := ellB hn
  have b : 2 ∣ part n := by unfold part;split <;> unfold special at * <;> omega
  exact le_antisymm (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) b) a
lemma ellOther {n : ℕ} (hn : 145 ≤ n) (h : n%4≠0) : 3 ≤ ell n := by
  have a := ellB hn
  have b : part n % 2 = 1 := by unfold part;split <;> unfold special at * <;> omega
  have d : ell n ∣ part n := Nat.minFac_dvd _
  by_contra! c
  rw [show ell n = 2 by omega] at d
  omega
lemma sigmaOne {n : ℕ} (hn : 0 < n) : 1 ≤ sigma n := by
  have one : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  simpa [reci,sigma] using (Finset.single_le_sum (f:=reci) (fun i _ => by unfold reci;positivity) one)
lemma witness {n : ℕ} (hn : 145 ≤ n) :
    2*(mult n:ℝ)*unit3 (ell n) ≤ observed (n-1) := by
  by_cases f : n%4=0
  · have ns : ¬special n := by unfold special;omega
    have w := fourCells (show 0<n/4 by omega)
    rw [show 4*(n/4)=n by omega] at w
    simpa [mult,ns,ellFour hn f] using w
  have l := ellOther hn f
  obtain ⟨t,ht⟩ := Nat.minFac_dvd (part n)
  have e : t*ell n = part n := by rw [mul_comm];exact ht.symm
  have tp : 0<t := by
    have := (partB hn).1
    by_contra! h
    rw [show t=0 by omega,zero_mul] at e
    omega
  by_cases s : special n
  · have w := evenCells l tp
    rw [e,show 2*part n=n by simp [part,s];unfold special at s;omega] at w
    norm_num [mult,s]
    exact w
  · have w := oddCells l tp
    rw [e] at w
    simpa [mult,part,s] using w
lemma pairPos {m : ℕ} (hm : 2≤m) {f : ℕ → ℕ → ℝ} (h : ∀ i j, 0 < f i j) : 0 < pairs m f := by
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => ?_) ⟨0,Finset.mem_range.mpr (by omega),?_⟩
  · split <;> first | exact le_rfl | exact (h _ _).le
  refine Finset.sum_pos' (fun j _ => ?_) ⟨1,Finset.mem_range.mpr (by omega),?_⟩
  · split <;> first | exact le_rfl | exact (h _ _).le
  · simp [h]
lemma crossP {m : ℕ} (hm : 2≤m) : 0 < cross m (V m) := by
  rw [cross_eq];exact pairPos hm (fun _ _ => mul_pos (kn _ _) (kn _ _))
lemma goodSign {n : ℕ} (hn : 145≤n) (g : Good n) : expected (n-1) < observed (n-1) := by
  have a := crossP (show 2≤n-1 by omega)
  have b : cross (n-1) (V (n-1)) ≤ massV n ^ 2 := sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have p : 0 < (n:ℝ)-2 := by
    have : (145:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have q : 0 < (ell n:ℝ) := by exact_mod_cast (show 0<ell n by have := ellB hn;omega)
  unfold expected
  rw [show ((n-1:ℕ):ℝ)-1 = n-2 by rw [Nat.cast_sub (by omega : 1≤n)];push_cast;ring]
  refine lt_of_le_of_lt (mul_le_mul (mean_upper _) (div_le_div_of_nonneg_right b p.le) (div_pos a p).le (by norm_num)) (lt_of_lt_of_le ?_ (witness hn))
  unfold unit3
  unfold Good at g
  field_simp
  nlinarith only [g]
end Study03
