import Spec
import Edge

noncomputable section
namespace Pairing.Work.Growth.Dichotomy
open Finset Board
open scoped Classical
set_option maxHeartbeats 2200000

variable {n : ℕ}

private theorem cost_eq (i m : ℕ) :
    Arrival.kernel 1 i m = (cost (m+1) (i+1) : ℝ)⁻¹ := by
  have eq : (cost (m+1) (i+1) : ℝ) * (Nat.gcd (i+1) (m+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(m+1 : ℕ) := by
    suffices cost (m+1) (i+1) * (Nat.gcd (i+1) (m+1))^2 = (i+1)*(m+1) by
      exact_mod_cast this
    rw [cost,sq,mul_mul_mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have pos := Nat.gcd_pos_of_pos_left (m+1) (Nat.succ_pos i)
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (cost (m+1) (i+1) : ℝ),← div_div,div_self (by positivity),one_div]

private def leg (n : ℕ) (i : Fin (n-1)) := Arrival.kernel 1 i.val (n-1)
private theorem pos (i : Fin (n-1)) : 0 < leg n i := Study03.kn _ _
private theorem bound (i : Fin (n-1)) : i.val+1 < n := by omega
private def idx (i : ℕ) (ip : 0 < i) (il : i < n) : Fin (n-1) := ⟨i-1,by omega⟩
private theorem ident {i : ℕ} (ip : 0 < i) (il : i < n) :
    (idx i ip il).val + 1 = i := Nat.sub_add_cancel ip

private theorem better {i j : Fin (n-1)} (h : cost n (i.val+1) < cost n (j.val+1)) :
    leg n j < leg n i := by
  have hn : n-1+1 = n := by have := i.isLt; omega
  have pp := pos i
  unfold leg at *
  rw [cost_eq,hn] at pp
  rw [cost_eq,cost_eq,hn]
  simpa only [one_div] using one_div_lt_one_div_of_lt (inv_pos.mp pp)
    (show (cost n (i.val+1) : ℝ) < cost n (j.val+1) by exact_mod_cast h)

def RunnerSpec (n : ℕ) : Prop :=
  ∃ t : ℕ, (0 < t ∧ t < n) ∧
    (∀ i : ℕ, 0 < i → i < n → i ≠ t → cost n t < cost n i) ∧
    (∀ j : ℕ, 0 < j → j < n → j ≠ t →
      (∀ i : ℕ, 0 < i → i < n → i ≠ t → cost n j ≤ cost n i) →
      ((j = 2*t ∨ t = 2*j) ↔ IsPersistent n))

private theorem withTop (t : Fin (n-1)) (j : Fin (n-1)) (ne : t ≠ j)
    (run : ∀ k : Fin (n-1), k ≠ t → leg n k ≤ leg n j)
    (rule : ∀ b : ℕ, 0 < b → b < n → b ≠ t.val+1 →
      (∀ i : ℕ, 0 < i → i < n → i ≠ t.val+1 → cost n b ≤ cost n i) →
      ((b = 2*(t.val+1) ∨ t.val+1 = 2*b) ↔ IsPersistent n)) :
    (j.val+1 = 2*(t.val+1) ∨ t.val+1 = 2*(j.val+1)) ↔ IsPersistent n := by
  apply rule _ (by omega) (bound j) (by omega)
  intro i ip il ine
  have hi := ident ip il
  by_contra! h
  rw [← hi] at h
  exact (not_lt_of_ge (run (idx i ip il) (by omega))) (better h)

theorem aligned (hn : 4 ≤ n) (spec : RunnerSpec n) :
    ∃ b : ℝ, 0 < b ∧ (∀ k ∈ acPairs (n-1), aeV 1 k ≤ b) ∧
    (∃ k ∈ acPairs (n-1), aeV 1 k = b) ∧
    (∀ k ∈ acPairs (n-1), aeV 1 k = b → (aeW 1 k = 1/2 ↔ IsPersistent n)) := by
  obtain ⟨t₀,⟨tp,tl⟩,top,rule⟩ := spec
  let t := idx t₀ tp tl
  have ht : t.val+1 = t₀ := ident tp tl
  rw [← ht] at top rule
  have best (i : Fin (n-1)) (ine : i ≠ t) : leg n i < leg n t :=
    better (top _ (by omega) (bound i) (by omega))
  obtain ⟨w,hw,maxw⟩ := exists_max_image (acPairs (n-1)) (aeV 1) (aeNE (by omega))
  refine ⟨aeV 1 w, mul_pos (pos w.1) (pos w.2), maxw, ⟨w,hw,rfl⟩, ?_⟩
  rintro ⟨i,j⟩ hk e
  have ne : i ≠ j := (mem_filter.mp hk).2
  have cmp (x y : Fin (n-1)) (h : x ≠ y) :
      leg n x * leg n y ≤ leg n i * leg n j :=
    (maxw (x,y) (mem_filter.mpr ⟨mem_univ _,h⟩)).trans_eq e.symm
  rw [edgeEq hk]
  dsimp only
  by_cases it : i = t
  · subst i
    apply withTop t j ne _ rule
    exact fun k kn => le_of_mul_le_mul_left (cmp t k kn.symm) (pos t)
  by_cases jt : j = t
  · subst j
    rw [or_comm]
    apply withTop t i (Ne.symm it) _ rule
    exact fun k kn => le_of_mul_le_mul_right (cmp k t kn) (pos t)
  exact False.elim ((not_lt_of_ge (cmp t j (Ne.symm jt))) (mul_lt_mul_of_pos_right (best i it) (pos j)))

#print axioms aligned
end Pairing.Work.Growth.Dichotomy
