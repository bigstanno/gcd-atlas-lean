import AUCGrid170b0
import AUCGrid170b1
import AUCGrid170b2
import AUCGrid170b3
import AUCGrid170b4
import AUCGrid170b5
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000
attribute [local irreducible] ahDom nScore aucSpan
theorem aucBand170 : aucSpan 170 17 2 2048 := (aucJoin (aucJoin (aucJoin (aucJoin (aucJoin auc170b0 auc170b1) auc170b2) auc170b3) auc170b4) auc170b5)

theorem aucDuo170 {a : ℝ} (lo : 1/1024 ≤ a) (up : a ≤ 1) : ahDom 170 a {1,17} :=
  aucHalf aucBand170 lo up

theorem aucUnique170 : ∃! a : ℝ, 0 < a ∧ nScore a 170 = 1 :=
  aucFromHalf (p:=5) (q:=17) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => aucDuo170 l u)

#print axioms aucGood170
#print axioms aucBand170
#print axioms aucDuo170
#print axioms aucUnique170
end Pairing.Work.Growth
