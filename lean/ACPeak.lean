import ABMinimum
import ACValley

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {m : ℕ} {a b c y : ℝ}

private def acEndpointPairs (m : ℕ) :=
  (univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 ≠ ij.2)

/-- A finite set of possible shuffled breakpoints. The two ordered pairs
can overlap but both must be off diagonal. -/
def acNullSet (m : ℕ) : Finset ℝ :=
  ((acEndpointPairs m) ×ˢ (acEndpointPairs m)).image
    (fun t => -Real.log (aaAtom t.1.1 t.1.2 t.2.1 t.2.2))

theorem acNullMemPair : y ∈ acNullSet m ↔
    ∃ i j k l : Fin m, i ≠ j ∧ k ≠ l ∧ y = -Real.log (aaAtom i j k l) := by
  simp only [acNullSet, mem_image, mem_product, acEndpointPairs, mem_filter,
    mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,⟨ij,kl⟩,e⟩
    exact ⟨i,j,k,l,ij,kl,e.symm⟩
  · rintro ⟨i,j,k,l,ij,kl,e⟩
    exact ⟨((i,j),(k,l)),⟨ij,kl⟩,e.symm⟩

/-- The finite set built from two pairs captures precisely the knots of
all permutations. Two transpositions suffice to realize any such pair. -/
theorem acNullMem : y ∈ acNullSet m ↔
    ∃ (σ : Perm (Fin m)) (i j : Fin m), i ≠ j ∧ y = -Real.log (zAtom σ i j) := by
  rw [acNullMemPair]
  constructor
  · rintro ⟨i,j,k,l,ij,kl,rfl⟩
    let σ : Perm (Fin m) := (swap i k).trans (swap (swap i k j) l)
    have d : k ≠ swap i k j := by simpa using (swap i k).injective.ne ij
    have si : σ i = k := by simp [σ,swap_apply_of_ne_of_ne d kl]
    have sj : σ j = l := by simp [σ]
    exact ⟨σ,i,j,ij,by rw [zAtom,si,sj,aaAtom]⟩
  · rintro ⟨σ,i,j,ij,h⟩
    exact ⟨i,j,σ i,σ j,ij,σ.injective.ne ij,h⟩

theorem acObsSubsetNull (m : ℕ) : acObsSet m ⊆ acNullSet m := by
  intro x hx
  obtain ⟨i,j,ij,e⟩ := acObsMem.mp hx
  exact acNullMem.mpr ⟨1,i,j,ij,e⟩

attribute [local irreducible] aaG aaOne zAtom

/-- A gap in the shuffled support is simultaneously a gap in the observed
support. Each hinge, hence their difference, is affine throughout the gap. -/
theorem acAffine (ab : a < b) (bc : b < c)
    (no : ∀ y ∈ acNullSet m, y ≤ a ∨ c ≤ y) :
    (c-a)*aaG m b = (c-b)*aaG m a + (b-a)*aaG m c := by
  have each (σ : Perm (Fin m)) :=
    acOneEq ab bc σ (fun i j ij => no _ (acNullMem.mpr ⟨σ,i,j,ij,rfl⟩))
  have all : (c-a)*(∑ σ : Perm (Fin m), aaOne σ b) =
      (c-b)*(∑ σ : Perm (Fin m), aaOne σ a) + (b-a)*(∑ σ : Perm (Fin m), aaOne σ c) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun σ _ => each σ
  unfold aaG
  rw [mul_sub, each 1, ← mul_div_assoc, all]
  ring

/-- A positive excursion between strictly negative values must reach
a positive shuffled breakpoint strictly between them. -/
theorem acPeak (ab : a < b) (bc : b < c) (na : aaG m a < 0)
    (pb : 0 < aaG m b) (nc : aaG m c < 0) :
    ∃ y ∈ acNullSet m, a < y ∧ y < c ∧ 0 < aaG m y := by
  have conc : ∀ x y z : ℝ, x < y → y < z → (∀ w ∈ acNullSet m, w ≤ x ∨ z ≤ w) →
      (z-y)*(-aaG m x) + (y-x)*(-aaG m z) ≤ (z-x)*(-aaG m y) := by
    intro x y z xy yz no
    linarith only [acAffine xy yz no]
  obtain ⟨t,ht,at',tc,neg⟩ := acAtKnot (acNullSet m) (fun x => -aaG m x) ab bc
    (neg_nonneg.mpr na.le) (neg_neg_of_pos pb) (neg_nonneg.mpr nc.le) conc
  exact ⟨t,ht,at',tc,neg_neg_iff_pos.mp neg⟩

#print axioms acObsSubsetNull
#print axioms acAffine
#print axioms acPeak

#print axioms acNullMemPair
#print axioms acNullMem
end Pairing.Work.Growth
