import AULaw
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

/-- The additive precision identifies the coefficient uniquely, even
if a proposed competing law is tested only along arbitrarily large
primes, with no rate or uniqueness assumption on its chosen ties. -/
theorem auIdentify (hp : p.Prime) (pg : 3 ≤ p) {c : ℝ} (hc : 0 < c)
    (fit : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ q : ℕ, q.Prime ∧ N ≤ q ∧
      ∃ t : ℝ, 0 < t ∧ nScore t (2*(p*q)) = 1 ∧
        |t - Real.log (c*p*q)/Real.log p| < ε) : c = 8 := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have lp := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  by_contra h
  have ne : Real.log c ≠ Real.log 8 := fun e =>
    h (Real.log_injOn_pos hc (by norm_num) e)
  let d := (Real.log c - Real.log 8)/Real.log p
  have dp : 0 < |d| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr ne) lp.ne')
  have ep : 0 < |d|/2 := by positivity
  obtain ⟨N,f⟩ := auLaw hp pg ep
  obtain ⟨q,hq,g,t,tp,tie,near⟩ := fit _ ep N
  obtain ⟨v,_,_,uniq,close⟩ := f q hq g
  rw [uniq t tp tie] at near
  have qp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have de : d = (v - Real.log (8*(p:ℝ)*q)/Real.log p) -
      (v - Real.log (c*p*q)/Real.log p) := by
    simp only [d, Real.log_mul (show 8*(p:ℝ) ≠ 0 by positivity) qp.ne',
      Real.log_mul (show c*(p:ℝ) ≠ 0 by positivity) qp.ne',
      Real.log_mul (by norm_num : (8:ℝ) ≠ 0) pp.ne', Real.log_mul hc.ne' pp.ne']
    ring
  have r := lt_of_le_of_lt (abs_sub _ _) (add_lt_add close near)
  rw [← de] at r
  linarith only [r]

#print axioms auIdentify

end Pairing.Work.Growth
