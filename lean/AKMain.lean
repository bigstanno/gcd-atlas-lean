import AKClique
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2200000
attribute [local irreducible] ahDom
variable {K : Finset ℕ} {p q : ℕ} {a : ℝ}

theorem akHighBlock (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) (inc : q ∈ K)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^19 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a K := by
  have ha : 0 < a := by linarith
  have hn : 4 ≤ 2*(p*q) := by omega
  apply akTransfer ha ks
  have h := ajInterpolate hn (ajTwoFifths hp hq pg le size) (ajHalf hp hq pg size) lo hi
  have e : (↑(2*(p*q)-1:ℕ):ℝ) = (↑(2*(p*q):ℕ):ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*(p*q)),Nat.cast_one]
  rw [← e] at h
  unfold ajNull at h
  dsimp only at h
  rw [← mul_assoc] at h
  exact h.trans_le ((ajCompare pg le lo hi).trans (akClique ks hq one inc pg le ha))

/-- Every block containing 1 and the larger prime beats all losses. -/
theorem akAnyBlock (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) (inc : q ∈ K)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^19 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a K := by
  rcases le_total a (2/5) with t|t
  · exact ajLowBlocks size (ahCount hp hq) lo t ks one
  · exact akHighBlock ks one inc hp hq pg le (by omega) t hi

theorem akDuo (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^19 ≤ 2*(p*q)) (lo : 1/2048 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a {1,q} := by
  have ql := Nat.le_mul_of_pos_left q hp.pos
  refine akAnyBlock ?_ (by simp) (by simp) hp hq pg le size lo hi
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  exact mem_Icc.mpr (by omega)

#print axioms akAnyBlock
#print axioms akDuo
end Pairing.Work.Growth
