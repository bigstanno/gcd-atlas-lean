import AULaw
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

def avsClass (m r : ℕ) :=
  (acPairs m).filter (fun k => k.2.val+1 = r*(k.1.val+1) ∨ k.1.val+1 = r*(k.2.val+1))

variable {r : ℕ}

private theorem ascend {i j : ℕ} (hr : 2 ≤ r) (h : j+1 = r*(i+1)) : i < j := by
  have := Nat.mul_le_mul_right (i+1) hr
  omega

theorem avsCount (m : ℕ) (hr : 2 ≤ r) : (avsClass m r).card = 2*(m/r) := by
  let F := (acPairs m).filter (fun k => k.2.val+1 = r*(k.1.val+1))
  let B := (acPairs m).filter (fun k => k.1.val+1 = r*(k.2.val+1))
  have eq : avsClass m r = F ∪ B := by rw [avsClass,filter_or]
  have dis : Disjoint F B := by
    refine disjoint_left.mpr fun k hf hb => ?_
    exact (ascend hr (mem_filter.mp hf).2).not_ge (ascend hr (mem_filter.mp hb).2).le
  have count : B.card = F.card := by
    apply card_bij (fun k _ => k.swap)
    · intro k hk
      obtain ⟨h,d⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Ne.symm (mem_filter.mp h).2⟩,d⟩
    · intro k _ l _ e
      exact Prod.swap_injective e
    · intro k hk
      obtain ⟨h,d⟩ := mem_filter.mp hk
      exact ⟨k.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Ne.symm (mem_filter.mp h).2⟩,d⟩,rfl⟩
  have f : F.card = m/r := by
    rw [← card_range (m/r)]
    apply card_bij (fun k _ => k.1.val)
    · intro k h
      have d := (mem_filter.mp h).2
      rw [mem_range,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (by omega),mul_comm,← d]
      omega
    · intro k hk l hl h
      have dk := (mem_filter.mp hk).2
      have dl := (mem_filter.mp hl).2
      rw [h] at dk
      exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
    · intro x hx
      rw [mem_range,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (by omega),mul_comm] at hx
      have := Nat.mul_le_mul_right (x+1) hr
      let i : Fin m := ⟨x,by omega⟩
      let j : Fin m := ⟨r*(x+1)-1,by omega⟩
      refine ⟨(i,j),?_,rfl⟩
      have ne : i ≠ j := by
        intro e
        have : x = r*(x+1)-1 := congrArg Fin.val e
        omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,
        show r*(x+1)-1+1=r*(x+1) by omega⟩
  rw [eq,card_union_of_disjoint dis,count,f,two_mul]

private theorem multiple {i j : ℕ} (hr : 2 ≤ r) (h : j+1 = r*(i+1)) :
    Arrival.kernel 1 i j = 1/(r:ℝ) := by
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,h,
    Nat.gcd_eq_left (dvd_mul_left _ _)]
  push_cast
  have : 0 < r := by omega
  field_simp

theorem avsWeight (hr : 2 ≤ r) {k : Fin m × Fin m} (hk : k ∈ avsClass m r) :
    aeW 1 k = 1/(r:ℝ) := by
  unfold aeW
  rcases (mem_filter.mp hk).2 with h|h
  · exact multiple hr h
  rw [← multiple hr h,Study03.kernelValue,Study03.kernelValue,Nat.gcd_comm,
    mul_comm (Arrival.size k.1)]

theorem avsLayer (m : ℕ) (hr : 2 ≤ r) (a : ℝ) :
    ∑ k ∈ avsClass m r, (aeW 1 k * 2)^a = 2*↑(m/r) * ((2:ℝ)/r)^a := by
  calc
    _ = ∑ _k ∈ avsClass m r, ((2:ℝ)/r)^a := by
      refine sum_congr rfl fun i hi => ?_
      rw [avsWeight hr hi,show (1:ℝ)/r*2=2/r by ring]
    _ = _ := by rw [sum_const, nsmul_eq_mul,avsCount _ hr]; push_cast; rfl

theorem avsDisjoint (m : ℕ) {b : ℕ} (hr : 2 ≤ r) (hb : 2 ≤ b) (ne : r ≠ b) :
    Disjoint (avsClass m r) (avsClass m b) := by
  refine disjoint_left.mpr fun k hk h => ?_
  have eq := (avsWeight hr hk).symm.trans (avsWeight hb h)
  rw [one_div,one_div,inv_inj] at eq
  exact ne (by exact_mod_cast eq)

#print axioms avsCount
#print axioms avsWeight
#print axioms avsLayer
#print axioms avsDisjoint
end Pairing.Work.Growth
