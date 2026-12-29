import Limits
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

-- Potential on positive coprime pairs. The children encode Euclidean subtraction.
def pot (p : Pair) : ℝ := 1 / ((p.1:ℝ)^2 * p.2)
def cost (p : Pair) : ℝ := 1 / ((p.1:ℝ) * (p.1+(p.2:ℝ))^2)
def L (p : Pair) : Pair := (p.1+p.2,p.2)
def Rr (p : Pair) : Pair := (p.1,p.1+p.2)
def box (m : ℕ) := ((Finset.range (m+1)) ×ˢ (Finset.range (m+1))).filter
  (fun p => 0<p.1 ∧ 0<p.2 ∧ p.1.Coprime p.2)
lemma box_mem (p : Pair) (m : ℕ) : p ∈ box m ↔
    p.1 ≤ m ∧ p.2 ≤ m ∧ 0<p.1 ∧ 0<p.2 ∧ p.1.Coprime p.2 := by
  simp only [box,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff]
  tauto

lemma splitPot (p : Pair) (a : 0 < p.1) (b : 0 < p.2) :
    pot p = cost p + pot (L p) + pot (Rr p) := by
  simp only [pot, cost, L, Rr, Nat.cast_add]
  field_simp
  ring

lemma cover (m : ℕ) : box m ⊆
    insert (1,1) (((box m).image L) ∪ ((box m).image Rr)) := by
  rintro ⟨a,b⟩ hp
  simp only [box_mem] at hp
  obtain ⟨u,v,ha,hb,h⟩ := hp
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  rcases lt_trichotomy a b with lt|eq|gt
  · right; right
    exact ⟨(a,b-a),(box_mem _ _).mpr ⟨u,by dsimp;omega,ha,by dsimp;omega,
      (Nat.coprime_sub_self_right lt.le).mpr h⟩,by simp [Rr,Nat.add_sub_of_le lt.le]⟩
  · subst b
    left
    have e : a = 1 := by simpa [Nat.Coprime] using h
    simp [e]
  · right; left
    exact ⟨(a-b,b),(box_mem _ _).mpr ⟨by dsimp;omega,v,by dsimp;omega,hb,
      (Nat.coprime_sub_self_left gt.le).mpr h⟩,by simp [L,Nat.sub_add_cancel gt.le]⟩

lemma tree (m : ℕ) : ∑ p ∈ box m, cost p ≤ 1 := by
  classical
  let A := (box m).image L
  let B := (box m).image Rr
  have nn (p : Pair) : 0 ≤ pot p := by unfold pot; positivity
  have hi : ∑ p ∈ box m, pot p ≤ ∑ p ∈ insert (1,1) (A ∪ B), pot p :=
    Finset.sum_le_sum_of_subset_of_nonneg (cover m) (fun i _ _ => nn i)
  have miss : (1,1) ∉ A ∪ B := by
    simp only [A,B,Finset.mem_union,Finset.mem_image,box_mem,L,Rr,Prod.mk.injEq]
    rintro (⟨p,h,e⟩|⟨p,h,e⟩) <;> omega
  rw [Finset.sum_insert miss, show pot (1,1)=1 by norm_num [pot]] at hi
  have u : ∑ p ∈ A ∪ B, pot p + ∑ p ∈ A ∩ B, pot p = ∑ p ∈ A, pot p + ∑ p ∈ B, pot p := Finset.sum_union_inter
  have n : 0 ≤ ∑ p ∈ A ∩ B, pot p := Finset.sum_nonneg (fun i _ => nn i)
  have a : ∑ p ∈ A, pot p = ∑ p ∈ box m, pot (L p) := by
    apply Finset.sum_image
    rintro ⟨x,y⟩ _ ⟨z,w⟩ _ e
    simp [L] at e
    simp; omega
  have b : ∑ p ∈ B, pot p = ∑ p ∈ box m, pot (Rr p) := by
    apply Finset.sum_image
    rintro ⟨x,y⟩ _ ⟨z,w⟩ _ e
    simp [Rr] at e
    simp; omega
  have eq : ∑ p ∈ box m, pot p = ∑ p ∈ box m, (cost p + pot (L p) + pot (Rr p)) :=
    Finset.sum_congr rfl fun p hp => splitPot p ((box_mem p m).mp hp).2.2.1
      ((box_mem p m).mp hp).2.2.2.1
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at eq
  linarith
#print axioms tree
end Study03

