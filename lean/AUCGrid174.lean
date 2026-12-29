import AUCGrid174b0
import AUCGrid174b1
import AUCGrid174b2
import AUCGrid174b3
import AUCGrid174b4
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000
attribute [local irreducible] ahDom nScore aucSpan
theorem aucBand174 : aucSpan 174 29 2 2048 := (aucJoin (aucJoin (aucJoin (aucJoin auc174b0 auc174b1) auc174b2) auc174b3) auc174b4)

theorem aucDuo174 {a : ℝ} (lo : 1/1024 ≤ a) (up : a ≤ 1) : ahDom 174 a {1,29} :=
  aucHalf aucBand174 lo up

theorem aucUnique174 : ∃! a : ℝ, 0 < a ∧ nScore a 174 = 1 :=
  aucFromHalf (p:=3) (q:=29) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => aucDuo174 l u)

#print axioms aucGood174
#print axioms aucBand174
#print axioms aucDuo174
#print axioms aucUnique174
end Pairing.Work.Growth
