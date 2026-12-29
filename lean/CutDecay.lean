import LogDecay
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def cut (m : ℕ) := (box m).filter (fun p => p.1+p.2≤m)
def rim (m : ℕ) := box m \ cut m
lemma cm (p : Pair) (m : ℕ) : p ∈ cut m ↔
    p.1+p.2≤m ∧ 0<p.1 ∧ 0<p.2 ∧ p.1.Coprime p.2 := by
  simp only [cut,Finset.mem_filter,box_mem]; constructor
  · exact fun h => ⟨h.2,h.1.2.2⟩
  · exact fun h => ⟨⟨by omega,by omega,h.2⟩,h.1⟩

lemma branch (m : ℕ) (hm : 1≤m) (f : Pair → ℝ) :
    ∑ p ∈ box m, f p = f (1,1) + (∑ p ∈ cut m, (f (L p)+f (Rr p))) := by
  let A := (cut m).image L
  let B := (cut m).image Rr
  have eq : box m = insert (1,1) (A ∪ B) := by
    ext ⟨a,b⟩
    simp only [box_mem,A,B,Finset.mem_insert,Finset.mem_union,Finset.mem_image,cm]
    constructor
    · rintro ⟨u,v,ha,hb,h⟩
      rcases lt_trichotomy a b with lt|e|gt
      · right;right
        exact ⟨(a,b-a),⟨by dsimp;omega,ha,by dsimp;omega,(Nat.coprime_sub_self_right lt.le).mpr h⟩,
          by simp [Rr,Nat.add_sub_of_le lt.le]⟩
      · subst b
        have : a=1 := by simpa [Nat.Coprime] using h
        simp [this]
      · right;left
        exact ⟨(a-b,b),⟨by dsimp;omega,by dsimp;omega,hb,(Nat.coprime_sub_self_left gt.le).mpr h⟩,
          by simp [L,Nat.sub_add_cancel gt.le]⟩
    · rintro (h|⟨⟨x,y⟩,⟨t,i,j,c⟩,h⟩|⟨⟨x,y⟩,⟨t,i,j,c⟩,h⟩)
      · simp at h; simp [h.1,h.2,hm]
      · simp [L] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨t,by omega,by omega,j,by simpa [Nat.Coprime] using c⟩
      · simp [Rr] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨by omega,t,i,by omega,by simpa [Nat.Coprime,add_comm x y] using c⟩
  have miss : (1,1) ∉ A ∪ B := by
    simp only [A,B,Finset.mem_union,Finset.mem_image,cm,L,Rr,Prod.mk.injEq]
    rintro (⟨p,h,e⟩|⟨p,h,e⟩) <;> omega
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    simp only [A,B,Finset.mem_image,cm,L,Rr]
    rintro p ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    simp at e;omega
  rw [eq,Finset.sum_insert miss,Finset.sum_union dis,Finset.sum_add_distrib]
  unfold A B
  rw [Finset.sum_image,Finset.sum_image]
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ e;simp [Rr] at e;simp;omega
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ e;simp [L] at e;simp;omega

lemma balance (m : ℕ) (hm : 1≤m) (f g : Pair → ℝ)
    (h : ∀ p ∈ cut m, f p = g p + (f (L p)+f (Rr p))) :
    (∑ p ∈ rim m, f p) + (∑ p ∈ cut m, g p) = f (1,1) := by
  have a := Finset.sum_sdiff (f:=f) (show cut m ⊆ box m from Finset.filter_subset _ _)
  rw [Finset.sum_congr rfl h,Finset.sum_add_distrib] at a
  unfold rim
  linarith [branch m hm f]
end Study03
