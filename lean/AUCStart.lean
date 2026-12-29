import AUCSpan
import ATGSplit
noncomputable section
namespace Pairing.Work.Growth
open Board
attribute [local irreducible] nScore ahDom
theorem aucHalf {n q : ℕ} (h : aucSpan n q 2 2048) {a : ℝ}
    (lo : 1/1024 ≤ a) (up : a ≤ 1) : ahDom n a {1,q} :=
  h a ((by norm_num : ((2:ℕ):ℝ)/2048 = 1/1024).le.trans lo) (by norm_num; exact up)

theorem aucFromHalf {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (small : q < 256)
    (h : ∀ a : ℝ, 1/1024 ≤ a → a ≤ 1 → ahDom (2*(p*q)) a {1,q}) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  apply (atgGapIff hp hq pg le).mpr
  intro a lo hi
  rw [atgStart,ite_eq_right (not_le.mpr small)] at lo
  rw [atgStop,ite_eq_right (by omega : ¬1582 ≤ q)] at hi
  have ql := Nat.le_mul_of_pos_left q hp.pos
  apply ahToScore (by omega) (by linarith) _ (h a lo.le hi.le)
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  exact Finset.mem_Icc.mpr (by omega)

#print axioms aucHalf
#print axioms aucFromHalf
end Pairing.Work.Growth
