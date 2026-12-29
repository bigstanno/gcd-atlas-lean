import AEMeans
import ZEvery
import ZMain
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 2200000
variable {p q : ℕ}
attribute [local irreducible] nScore

def aeCut (q : ℕ) : ℝ := if 4096 ≤ q then 1/2 else 1

theorem aeTail (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    ∃ v, ZShape (2*(p*q)) (aeCut q) v := by
  unfold aeCut
  split
  · exact zHalfPair hp hq pg le (by assumption)
  · obtain ⟨v,hv,_⟩ := (zEvery hp hq pg le).2.2
    exact ⟨v,hv⟩

theorem aeRoom (q : ℕ) : 1/2048 < aeCut q := by unfold aeCut; split <;> norm_num

theorem aeTwo (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {a b : ℝ} (ap : 0 < a) (lt : a < b)
    (ea : nScore a (2*(p*q)) = 1) (eb : nScore b (2*(p*q)) = 1) :
    1/2048 < a ∧ a < aeCut q ∧ adRemaining p q := by
  refine ⟨lt_of_not_ge fun h => (aeWide hp hq pg le ap h).ne' ea, ?_,
    (adNeedsLate hp hq pg le ap lt ea eb).2⟩
  obtain ⟨v,h⟩ := aeTail hp hq pg le
  by_contra hi
  exact lt.ne (((zRootOnly h a (le_of_not_gt hi)).mp ea).trans
    ((zRootOnly h b ((le_of_not_gt hi).trans lt.le)).mp eb).symm)

theorem aeGapIff (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    (∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1) ↔
      ∀ a : ℝ, 1/2048 < a → a < aeCut q → 1 < nScore a (2*(p*q)) := by
  have hn : 3 ≤ 2*(p*q) := by have := Nat.mul_le_mul pg (pg.trans le); omega
  have cp := aeRoom q
  obtain ⟨v,h⟩ := aeTail hp hq pg le
  have vp : 0 < v := (show (0:ℝ) < 1/2048 by norm_num).trans (cp.trans h.1)
  constructor
  · intro he a l r
    by_contra! ht
    have hr := h.2.2.1 _ le_rfl h.1
    obtain ⟨b,hb,eq⟩ := intermediate_value_Icc r.le (nScoreContinuous hn).continuousOn
      (show (1:ℝ) ∈ Set.Icc (nScore a (2*(p*q))) (nScore (aeCut q) (2*(p*q))) from ⟨ht,hr.le⟩)
    have bp := ((show (0:ℝ) < 1/2048 by norm_num).trans l).trans_le hb.1
    exact (hb.2.trans_lt h.1).ne (he.unique ⟨bp,eq⟩ ⟨vp,h.2.1⟩)
  · intro g
    refine ⟨v,⟨vp,h.2.1⟩,?_⟩
    rintro a ⟨ap,e⟩
    rcases le_or_gt a (1/2048) with l|l
    · exact False.elim ((aeWide hp hq pg le ap l).ne' e)
    rcases lt_or_ge a (aeCut q) with r|r
    · exact False.elim ((g a l r).ne' e)
    exact (zRootOnly h a r).mp e

#print axioms aeGapIff
#print axioms aeTwo
end Pairing.Work.Growth
