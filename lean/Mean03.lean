import Tree
import Lower
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def node (p : P) : Pair := (p.val.2+1,p.val.1-p.val.2)
lemma contribution (p : P) (h : p.val.2 < p.val.1) :
    fee p = 2 * cost (node p) := by
  have t : p.val.2+1+(p.val.1-p.val.2) = p.val.1+1 := by omega
  unfold fee node cost size
  rw [ite_eq_left h]
  dsimp only
  rw [← Nat.cast_add,t]
  push_cast
  rw [one_div,mul_inv]

lemma mean_upper (m : ℕ) : edges 1 m / m ≤ 2 := by
  have h := grouped 1 m
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro s
  let f := s.filter (fun p => p.val.2 < p.val.1)
  have keep (p : P) (hp : p ∈ f) := (Finset.mem_filter.mp hp).2
  let b := s.sup (fun p => p.val.1)
  have ins : f.image node ⊆ box b := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have k := keep p hp
    have u : p.val.1 ≤ b := Finset.le_sup (f:=fun p : P => p.val.1) (Finset.mem_filter.mp hp).1
    have cop : (p.val.1+1).Coprime (p.val.2+1) := p.property
    have l := (Nat.coprime_sub_self_right (show p.val.2+1 ≤ p.val.1+1 by omega)).mpr cop.symm
    rw [show p.val.1+1-(p.val.2+1)=p.val.1-p.val.2 by omega] at l
    rw [box_mem]
    simp only [node]
    exact ⟨by omega,by omega,by omega,by omega,l⟩
  have inj : Set.InjOn node ↑f := by
    intro a ha b hb e
    have u := keep a ha
    have v := keep b hb
    simp only [node,Prod.mk.injEq] at e
    apply Subtype.ext
    exact Prod.ext (by omega) (by omega)
  have eq : ∑ p ∈ s, piece 1 m p = ∑ p ∈ f, piece 1 m p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hn
    have ne : ¬ p.val.2 < p.val.1 := fun k => hn (Finset.mem_filter.mpr ⟨hp,k⟩)
    simp [piece,tri,ne]
  rw [eq]
  calc
    _ ≤ ∑ p ∈ f, 2*cost (node p) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [piece,← fee_eq,← contribution p (keep p hp)]
      exact mul_le_of_le_one_right (fee_nn p) (shareBound _ _).2
    _ = 2 * ∑ z ∈ f.image node, cost z := by rw [Finset.sum_image inj,Finset.mul_sum]
    _ ≤ 2 * ∑ z ∈ box b, cost z := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ins
        (by intros;unfold cost; positivity)) (by norm_num)
    _ ≤ 2 := by linarith [tree b]
#print axioms mean_upper
end Study03

