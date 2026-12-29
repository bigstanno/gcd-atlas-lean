import ZTiny
import ZMain
import ZEight
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


variable {p q : ℕ}
attribute [local irreducible] zObs zNull nScore

theorem zByEight (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (init : zNull (2*(p*q)) (Study03.unit3 p) 1 < 8) :
    ∃ v, ZShape (2*(p*q)) 1 v := by
  have pq := Nat.le_mul_of_pos_right p hq.pos
  have hn : 4 ≤ 2*(p*q) := by omega
  have hr : 0 < Study03.unit3 p := by unfold Study03.unit3; positivity
  have ne : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  exact zSingle hn hr (zPairDec hp hq pg le) init
    (fun x hx => by unfold zObs; exact zEight pg hq.pos ne x (zero_le_one.trans hx))
    (zLater 1 (zPairLimit hp hq pg le))

theorem zTinyShape (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (small : 2*(p*q) ≤ 144) : ∃ v, ZShape (2*(p*q)) 1 v :=
  zByEight hp hq pg le (zTiny hp hq pg le small)

#print axioms zByEight
#print axioms zTinyShape
end Pairing.Work.Growth
