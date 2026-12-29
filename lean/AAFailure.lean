import AAForward
import AAExtreme
import AALeft
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


attribute [local irreducible] nScore zAtom aaG
variable {m n p q : ℕ}

theorem aaUpperEnd (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    ∃ x : ℝ, aaG m x < 0 ∧ ∀ y : ℝ, x ≤ y → aaG m y ≤ 0 := by
  let m := 2*(p*q)-1
  obtain ⟨i,j,k,l,ij,kl,bound⟩ := aaExtreme hp hq pg le
  let σ : Perm (Fin m) := (swap i k).trans (swap (swap i k j) l)
  have d : k ≠ swap i k j := by simpa using (swap i k).injective.ne ij
  have si : σ i = k := by simp [σ,swap_apply_of_ne_of_ne d kl]
  have sj : σ j = l := by simp [σ]
  refine aaRight (σ:=σ) ij ?_
  intro a b ab
  unfold zAtom
  rw [si,sj]
  exact bound a b ab

/-- The first-power gap has at least two strict sign alternations in
increasing x = -t. The statement allows additional alternations. -/
theorem aaAlternation (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    ∃ a b c : ℝ, a < b ∧ b < c ∧ aaG m a < 0 ∧ 0 < aaG m b ∧ aaG m c < 0 := by
  have hn : 4 ≤ 2*(p*q) := by have := Nat.le_mul_of_pos_right p hq.pos; omega
  obtain ⟨eq,pos,_⟩ := zEvery hp hq pg le
  obtain ⟨a,neg,lo⟩ := aaLeft hp hq pg le
  obtain ⟨b,yes⟩ := aaSomeLinear hn (pos.trans_eq eq.symm)
  obtain ⟨c,last,hi⟩ := aaUpperEnd hp hq pg le
  exact ⟨a,b,c,lt_of_not_ge (fun h => yes.not_ge (lo _ h)),
    lt_of_not_ge (fun h => yes.not_ge (hi _ h)),neg,yes,last⟩

def AAFirstCut (m : ℕ) : Prop :=
  ∃ t : ℝ, (∀ x, x ≤ t → aaG m x ≤ 0) ∧ (∀ x, t ≤ x → 0 ≤ aaG m x)

theorem aaFirstFails (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    ¬ AAFirstCut (2*(p*q)-1) := by
  obtain ⟨_,b,c,_,bc,_,pos,neg⟩ := aaAlternation hp hq pg le
  rintro ⟨t,lo,hi⟩
  rcases le_total b t with h|h
  · exact pos.not_ge (lo b h)
  · exact neg.not_ge (hi c (h.trans bc.le))

theorem aaZeroes (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    ∃ a u b v c : ℝ, a < u ∧ u < b ∧ b < v ∧ v < c ∧ aaG m a < 0 ∧ aaG m u = 0 ∧
      0 < aaG m b ∧ aaG m v = 0 ∧ aaG m c < 0 := by
  obtain ⟨a,b,c,ab,bc,neg,pos,last⟩ := aaAlternation hp hq pg le
  have cont : Continuous (aaG (2*(p*q)-1)) := by
    have co (σ : Perm (Fin (2*(p*q)-1))) : Continuous (aaOne σ) := by
      unfold aaOne
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      by_cases e : i=j <;> simp only [e, ↓reduceIte] <;> fun_prop
    unfold aaG
    exact (co 1).sub ((continuous_finsetSum univ (fun σ _ => co σ)).div_const
      (Fintype.card (Perm (Fin (2*(p*q)-1))):ℝ))
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo ab.le cont.continuousOn ⟨neg,pos⟩
  obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' bc.le cont.continuousOn ⟨last,pos⟩
  exact ⟨a,u,b,v,c,hu.1,hu.2,hv.1,hv.2,neg,eu,pos,ev,last⟩

#print axioms aaUpperEnd
#print axioms aaAlternation
#print axioms aaFirstFails
#print axioms aaZeroes
end Pairing.Work.Growth
