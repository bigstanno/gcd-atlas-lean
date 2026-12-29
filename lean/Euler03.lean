import Logs03
import Check03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def reci (x : ℕ) := (x:ℝ)⁻¹
def sigma (n : ℕ) := ∑ i ∈ n.divisors, reci i
def euler (s : Finset ℕ) := ∏ p ∈ s, (p:ℝ) / (p-1)
def pool (n : ℕ) (s : Finset ℕ) := n.divisors.filter (fun d => d.primeFactors ⊆ s)
lemma splitRec (s : Finset ℕ) (p : ℕ) :
    ∑ d ∈ s, reci d =
    ∑ d ∈ s.filter (fun d => ¬p ∣ d), reci d + (p:ℝ)⁻¹ *
      ∑ k ∈ (s.filter (fun d => p ∣ d)).image (fun d => d/p), reci k := by
  have inj : Set.InjOn (fun d => d/p) ↑(s.filter (fun d => p ∣ d)) := by
    intro i hi j hj h
    have a := Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
    have b := Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
    exact a.symm.trans ((congrArg (p * ·) h).trans b)
  rw [Finset.sum_image inj,Finset.mul_sum, add_comm]
  conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not s (fun d => p ∣ d) reci]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have a : (p:ℝ) * (↑(i/p):ℝ) = ↑i := by exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
  unfold reci
  rw [← mul_inv,a]

lemma recMono {s t : Finset ℕ} (h : s ⊆ t) :
    ∑ d ∈ s, reci d ≤ ∑ d ∈ t, reci d :=
  Finset.sum_le_sum_of_subset_of_nonneg h (by intros;unfold reci;positivity)

lemma poolBound (n : ℕ) (s : Finset ℕ) (ok : ∀ p ∈ s, 2 ≤ p) :
    ∑ d ∈ pool n s, reci d ≤ euler s := by
  induction s using Finset.induction_on with
  | empty =>
    have sub : pool n ∅ ⊆ {1} := by
      intro d hd
      obtain ⟨mem,ss⟩ := Finset.mem_filter.mp hd
      have dp := Nat.pos_of_mem_divisors mem
      by_contra bad
      have ne : d ≠ 1 := by simpa using bad
      have h := ss ((Nat.minFac_prime ne).mem_primeFactors (Nat.minFac_dvd d) dp.ne')
      simp at h
    simpa [reci,euler] using recMono sub
  | @insert p s hp ih =>
    let A := pool n (insert p s)
    have h := splitRec A p
    have sub : A.filter (fun d => ¬ p ∣ d) ⊆ pool n s := by
      intro d hd
      obtain ⟨ad,nd⟩ := Finset.mem_filter.mp hd
      obtain ⟨mem,ss⟩ := Finset.mem_filter.mp ad
      refine Finset.mem_filter.mpr ⟨mem, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp (ss hq) with rfl|e
      · exact False.elim (nd (Nat.dvd_of_mem_primeFactors hq))
      · exact e
    have sub' : (A.filter (fun d => p ∣ d)).image (fun d => d/p) ⊆ A := by
      intro k hk
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨ad,pd⟩ := Finset.mem_filter.mp hd
      obtain ⟨mem,ss⟩ := Finset.mem_filter.mp ad
      have dv := Nat.div_dvd_of_dvd pd
      have z := Nat.mem_divisors.mp mem
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv.trans z.1,z.2⟩,
        (Nat.primeFactors_mono dv (Nat.pos_of_mem_divisors mem).ne').trans ss⟩
    have a := (recMono sub).trans (ih (fun q hq => ok q (Finset.mem_insert_of_mem hq)))
    have u := add_le_add a (mul_le_mul_of_nonneg_left (recMono sub') (inv_nonneg.mpr (Nat.cast_nonneg p)))
    rw [← h] at u
    have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast ok p (Finset.mem_insert_self _ _)
    have hp' : 0 < (p:ℝ) := by linarith
    have g := mul_le_mul_of_nonneg_left u hp'.le
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hp'.ne',one_mul] at g
    change ∑ d ∈ A, reci d ≤ _
    rw [euler,Finset.prod_insert hp,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    change _ ≤ (p:ℝ) * euler s
    linarith
theorem sigmaBound {n : ℕ} (hn : 0 < n) : sigma n ≤ euler n.primeFactors := by
  have h := poolBound n n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact le_trans (recMono (fun d hd => Finset.mem_filter.mpr ⟨hd,
    Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne'⟩)) h

lemma sigmaDouble {u : ℕ} (hu : 0 < u) (_odd : u%2=1) : sigma (2*u) ≤ 3/2*sigma u := by
  have a : (2*u).divisors.filter (fun d => ¬ 2 ∣ d) ⊆ u.divisors := by
    intro d hd
    obtain ⟨mem,nd⟩ := Finset.mem_filter.mp hd
    have co : d.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    exact Nat.mem_divisors.mpr ⟨co.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors mem),hu.ne'⟩
  have b : ((2*u).divisors.filter (fun d => 2 ∣ d)).image (fun d => d/2) ⊆ u.divisors := by
    intro d hd
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨mem,dv⟩ := Finset.mem_filter.mp hk
    refine Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ?_,hu.ne'⟩
    rw [Nat.mul_div_cancel' dv]
    exact Nat.dvd_of_mem_divisors mem
  unfold sigma
  rw [splitRec _ 2]
  push_cast
  linarith [recMono a,recMono b]
#print axioms sigmaBound
#print axioms sigmaDouble
end Study03
