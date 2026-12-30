import AEScore
import AUOEdge

noncomputable section
namespace Pairing.Work.Growth.Dichotomy
open Finset Board
open scoped Classical

theorem edgeLe {m : ℕ} {k : Fin m × Fin m} (hk : k ∈ acPairs m) :
    aeW 1 k ≤ 1/2 := by
  have ne : k.1.val ≠ k.2.val := fun e => (mem_filter.mp hk).2 (Fin.ext e)
  by_cases d : k.2.val+1 = 2*(k.1.val+1) ∨ k.1.val+1 = 2*(k.2.val+1)
  · exact (auoHeavy _ _ d).le
  exact (auoLight _ _ ne d).trans (by norm_num)

theorem edgeEq {m : ℕ} {k : Fin m × Fin m} (hk : k ∈ acPairs m) :
    aeW 1 k = 1/2 ↔ k.2.val+1 = 2*(k.1.val+1) ∨ k.1.val+1 = 2*(k.2.val+1) := by
  refine ⟨fun eq => ?_,auoHeavy _ _⟩
  have ne : k.1.val ≠ k.2.val := fun e => (mem_filter.mp hk).2 (Fin.ext e)
  by_contra d
  have h : aeW 1 k ≤ 1/3 := auoLight _ _ ne d
  rw [eq] at h
  norm_num at h

/-- Extend the count in AUOCount to all old-label sizes, including zero. -/
theorem edgeCount (m : ℕ) :
    ((acPairs m).filter (fun k => aeW 1 k = 1/2)).card = 2*(m/2) := by
  let F := (acPairs m).filter (fun k => k.2.val+1 = 2*(k.1.val+1))
  let B := (acPairs m).filter (fun k => k.1.val+1 = 2*(k.2.val+1))
  have eq : ((acPairs m).filter (fun k => aeW 1 k = 1/2)) = F ∪ B := by
    rw [show F ∪ B = (acPairs m).filter (fun k => k.2.val+1 = 2*(k.1.val+1) ∨
        k.1.val+1 = 2*(k.2.val+1)) from (filter_or ..).symm]
    exact filter_congr fun _ h => edgeEq h
  have dis : Disjoint F B := by
    refine disjoint_left.mpr fun k hf hb => ?_
    have f := (mem_filter.mp hf).2
    have b := (mem_filter.mp hb).2
    omega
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
  have f : F.card = m/2 := by
    rw [← card_range (m/2)]
    apply card_bij (fun k _ => k.1.val)
    · intro k h
      have e := (mem_filter.mp h).2
      rw [mem_range]
      omega
    · intro k hk l hl h
      have e := (mem_filter.mp hk).2
      have el := (mem_filter.mp hl).2
      exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
    · intro x hx
      rw [mem_range] at hx
      let i : Fin m := ⟨x,by omega⟩
      let j : Fin m := ⟨2*x+1,by omega⟩
      refine ⟨(i,j),?_,rfl⟩
      have ne : i ≠ j := by
        intro e
        have : x = 2*x+1 := congrArg Fin.val e
        omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,show 2*x+1+1=2*(x+1) by omega⟩
  rw [eq,card_union_of_disjoint dis,count,f,two_mul]

#print axioms edgeLe
#print axioms edgeEq
#print axioms edgeCount

end Pairing.Work.Growth.Dichotomy
