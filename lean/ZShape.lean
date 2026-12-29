import ZSingle
import ZPairTail
import ZSix
import ZOriginal
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {p q n : ℕ} {u v : ℝ}
attribute [local irreducible] zObs zNull nScore

def ZShape (n : ℕ) (u v : ℝ) : Prop :=
  u < v ∧ nScore v n = 1 ∧
    (∀ t : ℝ, u ≤ t → t < v → 1 < nScore t n) ∧
    (∀ t : ℝ, v < t → nScore t n < 1) ∧
    StrictAntiOn (fun t => nScore t n) (Set.Ici v)

theorem zRootOnly (h : ZShape n u v) (a : ℝ) (ha : u ≤ a) :
    nScore a n = 1 ↔ a = v := by
  refine ⟨fun eq => ?_,fun eq => eq.symm ▸ h.2.1⟩
  rcases lt_trichotomy a v with lt|e|gt
  · exact False.elim ((h.2.2.1 a ha lt).ne eq.symm)
  · exact e
  · exact False.elim ((h.2.2.2.1 a gt).ne eq)

theorem zPairFrom (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (hu : 0 ≤ u) (init : zNull (2*(p*q)) (Study03.unit3 p) u < 6) :
    ∃ v, ZShape (2*(p*q)) u v := by
  have pq := Nat.le_mul_of_pos_right p hq.pos
  have hn : 4 ≤ 2*(p*q) := by omega
  have hr : 0 < Study03.unit3 p := by unfold Study03.unit3; positivity
  exact zSingle hn hr (zPairDec hp hq pg le) init
    (fun x hx => by unfold zObs; exact zSix pg hq.pos x (hu.trans hx)) (zLater u (zPairLimit hp hq pg le))

theorem zBeyond (h : ZShape n u v) (hu : u ≤ 3/2) (hi : 1 < nScore (3/2) n) :
    3/2 < v := by
  rcases lt_trichotomy (3/2:ℝ) v with lt|eq|gt
  · exact lt
  · exact False.elim (hi.ne' ((zRootOnly h _ hu).mpr eq))
  · exact False.elim (hi.not_ge (h.2.2.2.1 _ gt).le)

#print axioms zRootOnly
#print axioms zPairFrom
#print axioms zBeyond
end Pairing.Work.Growth
