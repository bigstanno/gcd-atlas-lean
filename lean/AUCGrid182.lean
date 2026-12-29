import AUCGrid182b0
import AUCGrid182b1
import AUCGrid182b2
import AUCGrid182b3
import AUCGrid182b4
import AUCGrid182b5
import AUCGrid182b6
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000
attribute [local irreducible] ahDom nScore aucSpan
theorem aucBand182 : aucSpan 182 13 2 2048 := (aucJoin (aucJoin (aucJoin (aucJoin (aucJoin (aucJoin auc182b0 auc182b1) auc182b2) auc182b3) auc182b4) auc182b5) auc182b6)

theorem aucDuo182 {a : ℝ} (lo : 1/1024 ≤ a) (up : a ≤ 1) : ahDom 182 a {1,13} :=
  aucHalf aucBand182 lo up

theorem aucUnique182 : ∃! a : ℝ, 0 < a ∧ nScore a 182 = 1 :=
  aucFromHalf (p:=7) (q:=13) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => aucDuo182 l u)

#print axioms aucGood182
#print axioms aucBand182
#print axioms aucDuo182
#print axioms aucUnique182
end Pairing.Work.Growth
