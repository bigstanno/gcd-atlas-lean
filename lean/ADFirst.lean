import ADOrder
import ACStrict

namespace Pairing.Work.Growth
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local irreducible] aaG

/-- Expose the precise cutoff used in aaLeft so the root interval has exact endpoints. -/
theorem adAtFirst {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    aaG (2*(p*q)-1) (Real.log ((2*(p:ℝ))^2)) < 0 := by
  let m := 2*(p*q)-1
  let c := 1/(4*(p:ℝ)^2)
  have pp : 0 < p := hp.pos
  have cp : 0 < c := by unfold c; positivity
  have cap (i j : Fin m) (ne : i ≠ j) : zAtom 1 i j ≤ c :=
    zTriangle hp hq pg le i.isLt j.isLt (fun e => ne (Fin.ext e))
  obtain ⟨σ,i,j,ne,w⟩ := aaLeftShuffle pg hq.pos
  have high : c < zAtom σ i j := by
    rw [w]
    have pr : (3:ℝ) ≤ p := by exact_mod_cast pg
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have exactCut : Real.log ((2*(p:ℝ))^2) = -Real.log c := by
    unfold c
    rw [one_div,Real.log_inv,neg_neg,show (2*(p:ℝ))^2 = 4*(p:ℝ)^2 by ring]
  rw [exactCut]
  exact (aaLeftCriterion cp cap ne high).1

/-- Strict positivity at the second distinct observed square rules out
all additional roots and tangencies in the first observed gap. -/
theorem adFirst {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (pos : 0 < aaG (2*(p*q)-1) (Real.log ((adNext p q : ℝ)^2))) :
    let m := 2*(p*q)-1
    let a := Real.log ((2*(p:ℝ))^2)
    let b := Real.log ((adNext p q : ℝ)^2)
    ∃ u : ℝ, a < u ∧ u < b ∧ aaG m u = 0 ∧
      (∀ x, a ≤ x → x < u → aaG m x < 0) ∧
      (∀ x, u < x → x ≤ b → 0 < aaG m x) := by
  intro m a b
  have ord := adOrder hp hq pg le
  have sa : 0 < ((2*(p:ℝ))^2) := by exact_mod_cast acXsPos ord.1
  have sb : 0 < ((adNext p q : ℝ)^2) := by exact_mod_cast acXsPos ord.2.1
  have ab : a < b := Real.log_lt_log sa (by exact_mod_cast ord.2.2.1)
  have neg : aaG m a < 0 := adAtFirst hp hq pg le
  have fill {x y : ℝ} (ax : a ≤ x) (xy : x < y) (yb : y < b)
      (px : 0 ≤ aaG m x) : 0 < aaG m y := by
    apply acStrictMiddle xy yb px pos.le (.inr pos)
    intro w hw xw wb
    obtain ⟨d,hd,rfl⟩ := acFromX.mp hw
    rcases ord.2.2.2.1 d hd with h|h
    · have eq : Real.log (d : ℝ) = a := by rw [h]; unfold a; push_cast; rfl
      exact False.elim ((ax.trans_lt xw).ne eq.symm)
    · have ge : b ≤ Real.log (d : ℝ) := Real.log_le_log sb (by exact_mod_cast h)
      exact False.elim (wb.not_ge ge)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo ab.le (acContinuous m).continuousOn ⟨neg,pos⟩
  refine ⟨u,hu.1,hu.2,eu,?_,?_⟩
  · intro x ax xu
    by_contra! px
    exact (fill ax xu hu.2 px).ne' eu
  · intro x ux xb
    rcases xb.eq_or_lt with h|h
    · exact h.symm ▸ pos
    exact fill hu.1.le ux h eu.ge

#print axioms adAtFirst
#print axioms adFirst
end Pairing.Work.Growth
