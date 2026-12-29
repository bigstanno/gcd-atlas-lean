import ACStrict
import ACOuter
import ACEighteen
import ACInterior
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

open Board
attribute [local irreducible] aaG aaObs aaNull

theorem acExact18 : ¬ acWitness 17 := by
  rw [← acInteger (by decide : 2 ≤ 17)]
  exact acNoWitness18

theorem acArithmetic18 : acProductTest 17 :=
  (acInteriorIff (by decide)).mp acPassed18

theorem acUnique18 : ∃! x : ℝ, 0 < x ∧ nScore x 18 = 1 :=
  acProductUnique (p:=3) (q:=3) (by decide) (by decide) le_rfl le_rfl acArithmetic18

private theorem acFill {x y z : ℝ} (a : Real.log 36 ≤ x) (b : x < y) (c : y < z)
    (d : z ≤ Real.log 15824484) (px : 0 ≤ aaG 17 x) (pz : 0 ≤ aaG 17 z)
    (st : 0 < aaG 17 x ∨ 0 < aaG 17 z) : 0 < aaG 17 y :=
  acStrictMiddle b c px pz st fun _ he l r => acInterior18 he (a.trans_lt l) (r.trans_le d)

/-- On its active interval, G has exactly two zeros. Outside it G is identically zero. -/
theorem acShape18 :
    ∃ u v : ℝ, Real.log 36 < u ∧ u < Real.log 81 ∧
      Real.log 11329956 < v ∧ v < Real.log 15824484 ∧
      aaG 17 u = 0 ∧ aaG 17 v = 0 ∧
      (∀ x, x ≤ Real.log 12 → aaG 17 x = 0) ∧
      (∀ x, Real.log 12 < x → x < u → aaG 17 x < 0) ∧
      (∀ x, u < x → x < v → 0 < aaG 17 x) ∧
      (∀ x, v < x → x < Real.log 19476288 → aaG 17 x < 0) ∧
      (∀ x, Real.log 19476288 ≤ x → aaG 17 x = 0) := by
  have l : Real.log 36 < Real.log 81 := Real.log_lt_log (by norm_num) (by norm_num)
  have r : Real.log 11329956 < Real.log 15824484 := Real.log_lt_log (by norm_num) (by norm_num)
  have mid : Real.log 81 < Real.log 11329956 := Real.log_lt_log (by norm_num) (by norm_num)
  have n1 := acLeft18 (Real.log_lt_log (by norm_num) (by norm_num)) (le_refl (Real.log 36))
  have n2 := acRight18 (le_refl (Real.log 15824484)) (Real.log_lt_log (by norm_num) (by norm_num))
  have p1 := acBand18 acInnerBand.1 (mid.le.trans acInnerBand.2)
  have p2 := acBand18 (acInnerBand.1.trans mid.le) acInnerBand.2
  have co := (acContinuous 17)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo l.le co.continuousOn ⟨n1,p1⟩
  obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' r.le co.continuousOn ⟨n2,p2⟩
  refine ⟨u,v,hu.1,hu.2,hv.1,hv.2,eu,ev,fun _ => acFlatLeft18,?_,?_,?_,fun _ => acFlatRight18⟩
  · intro x xlo xu
    rcases le_or_gt x (Real.log 36) with h|h
    · exact acLeft18 xlo h
    by_contra! pos
    have bad := acFill h.le xu hu.2 (mid.trans r).le pos p1.le (.inr p1)
    exact bad.ne' eu
  · intro x ux xv
    rcases lt_trichotomy x (Real.log 81) with h|h|h
    · exact acFill hu.1.le ux h (mid.trans r).le eu.ge p1.le (.inr p1)
    · exact h.symm ▸ p1
    · exact acFill l.le h xv hv.2.le p1.le ev.ge (.inl p1)
  · intro x vx xhi
    rcases le_or_gt (Real.log 15824484) x with h|h
    · exact acRight18 h xhi
    by_contra! pos
    have bad := acFill (l.trans mid).le hv.1 vx h.le p2.le pos (.inl p2)
    exact bad.ne' ev

#print axioms acExact18
#print axioms acArithmetic18
#print axioms acUnique18
#print axioms acShape18
end Pairing.Work.Growth
