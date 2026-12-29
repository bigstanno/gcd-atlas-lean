import Glue03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma telesc (s : Finset ℕ) {l : ℕ} (hl : 2 ≤ l) (h : ∀ p ∈ s, l≤p) :
    euler s ≤ 1 + (s.card:ℝ)/(l-1) := by
  induction s using Finset.induction_on_min generalizing l with
  | empty => simp [euler]
  | insert p s hp ih =>
    have a := h p (Finset.mem_insert_self _ _)
    have b := ih (l:=l+1) (by omega) (fun q hq => by have := hp q hq;omega)
    have m : p ∉ s := fun t => (lt_irrefl _) (hp p t)
    have lp : (2:ℝ) ≤ l := by exact_mod_cast hl
    have ap : (l:ℝ) ≤ p := by exact_mod_cast a
    have d : 0 < (l:ℝ)-1 := by linarith
    have dp : 0 < (p:ℝ)-1 := by linarith
    have cmp : (p:ℝ)/(p-1) ≤ (l:ℝ)/(l-1) := by
      rw [div_le_div_iff₀ dp d];nlinarith
    push_cast at b
    rw [add_sub_cancel_right] at b
    rw [show euler (insert p s) = (p:ℝ)/(p-1)*euler s by unfold euler;rw [Finset.prod_insert m],
        Finset.card_insert_of_notMem m]
    apply le_trans (mul_le_mul_of_nonneg_left b (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_right cmp (by positivity))
    push_cast
    have lp' : (0:ℝ)<l := by linarith
    apply le_of_eq
    field_simp
    ring
lemma factorLog {n : ℕ} (hn : 145 ≤ n) (hl : 3 ≤ ell n) :
    (ell n:ℝ)*(sigma (part n)-1) ≤ 3/2*Real.log n := by
  let s := (part n).primeFactors
  have up := partB hn
  have u : 0<part n := by omega
  have m : ∀ p ∈ s, ell n ≤ p := fun p hp =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)
  have card : 3^s.card ≤ n := by
    apply le_trans _ ((Nat.le_of_dvd u (Nat.prod_primeFactors_dvd _)).trans up.2)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => hl.trans (m p hp)
  have h := Real.log_le_log (show (0:ℝ)<3^s.card by positivity) (by exact_mod_cast card : (3:ℝ)^s.card ≤ n)
  rw [Real.log_pow] at h
  have k : (s.card:ℝ) ≤ Real.log n := by nlinarith [logThree,Nat.cast_nonneg (α:=ℝ) s.card]
  have b := (sigmaBound u).trans (telesc s (by omega : 2 ≤ ell n) m)
  have l : (3:ℝ) ≤ ell n := by exact_mod_cast hl
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by rw [add_comm];exact b) : sigma (part n)-1 ≤ (s.card:ℝ)/(ell n-1)) (Nat.cast_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ)≤3/2))
  have d : 0 < (ell n:ℝ)-1 := by linarith
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) s.card]
#print axioms factorLog
end Study03
