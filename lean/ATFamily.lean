import ATCross
import ATGSplit
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {n p q i j : ℕ} {a : ℝ}

/-- In every member of the family, a genuine tie is missed by the
five-label numerator. Existence of a genuine tie uses the old tail proof. -/
theorem atEveryMiss (hq : q.Prime) (le : 3 ≤ q) :
    ∃ v : ℝ, ZShape (2*(3*q)) 1 v ∧ atGap q v < 0 := by
  obtain ⟨v,h,_⟩ := (zEvery (by decide : Nat.Prime 3) hq (by decide) le).2.2
  exact ⟨v,h,atGapAtTie (by omega) h.2.1⟩

theorem atFiveGapIff (hq : q.Prime) (big : 1582 ≤ q) :
    (∃! a : ℝ, 0 < a ∧ nScore a (2*(3*q)) = 1) ↔
      ∀ a : ℝ, 1/512 < a → a < 99/200 → 1 < nScore a (2*(3*q)) := by
  rw [atgGapIff (by decide : Nat.Prime 3) hq (by decide) (by omega)]
  simp only [atgStart,atgStop,ite_eq_left big,ite_eq_left (by omega : 256 ≤ q)]
  constructor
  · exact fun h a l u => h a l (by linarith)
  intro h a l u
  rcases lt_or_ge a (99/200) with t|t
  · exact h a l t
  exact atOfCore (by decide : 0 < 3) hq.pos (by omega)
    (sub_pos.mp (atFiveWin hq big t u.le))

/-- On the large range the two restricted ties precede the *unique*
true positive tie. Both restricted ties occur while the actual score exceeds one. -/
theorem atContrast (hq : q.Prime) (size : 5000000 ≤ 2*(3*q)) :
    ∃ u w v : ℝ, 1/4 < u ∧ u < 99/200 ∧ 1/2 < w ∧ w < v ∧ 3/2 < v ∧
      atGap q u = 0 ∧ atGap q w = 0 ∧ atGap q v < 0 ∧
      1 < nScore u (2*(3*q)) ∧ 1 < nScore w (2*(3*q)) ∧
      ∀ a : ℝ, 0 < a → (nScore a (2*(3*q)) = 1 ↔ a = v) := by
  have big : 1582 ≤ q := by omega
  obtain ⟨v,h,⟨u,ul,eu⟩,⟨w,wl,ew⟩⟩ := atTwoTies hq big
  obtain ⟨z,zb,zt,pre,post,_⟩ := atShape (by decide : Nat.Prime 3) hq (by decide) (by omega) size
  have e := (zRootOnly h z (by linarith)).mp zt
  subst z
  refine ⟨u,w,v,ul.1,ul.2,wl.1,wl.2,zb,eu,ew,atGapAtTie (by omega) h.2.1,
    pre u (by linarith [ul.1]) (by linarith [ul.2]),pre w (by linarith [wl.1]) wl.2,?_⟩
  intro a ap
  refine ⟨fun eq => ?_, fun eq => eq.symm ▸ zt⟩
  rcases lt_trichotomy a v with l|e|r
  · exact False.elim ((pre a ap l).ne' eq)
  · exact e
  · exact False.elim ((post a r).ne eq)

#print axioms atEveryMiss
#print axioms atFiveGapIff
#print axioms atContrast
end Pairing.Work.Growth
