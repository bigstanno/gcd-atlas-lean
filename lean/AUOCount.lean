import AEScore
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {m n i j : ℕ} {a : ℝ}

/-- Ordered doubling pairs among old labels. -/
def auoTop (m : ℕ) :=
  (acPairs m).filter (fun k => (k.2.val+1 = 2*(k.1.val+1)) ∨ (k.1.val+1 = 2*(k.2.val+1)))

private theorem auoForward (m : ℕ) :
    ((acPairs m).filter (fun k => k.2.val+1 = 2*(k.1.val+1))).card = m/2 := by
  rw [← card_range (m/2)]
  apply card_bij (fun k _ => k.1.val)
  · intro k h
    have eq := (mem_filter.mp h).2
    rw [mem_range]
    omega
  · intro k hk l hl h
    have eq := (mem_filter.mp hk).2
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

theorem auoCount (hn : 4 ≤ n) (even : Even n) :
    (auoTop (n-1)).card = n-2 := by
  let m := n-1
  let F := (acPairs m).filter (fun k => k.2.val+1 = 2*(k.1.val+1))
  let B := (acPairs m).filter (fun k => k.1.val+1 = 2*(k.2.val+1))
  have eq : auoTop m = F ∪ B := by rw [auoTop,filter_or]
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
  have f : F.card = m/2 := auoForward m
  rw [eq,card_union_of_disjoint dis,count,f]
  obtain ⟨k,hk⟩ := even
  unfold m
  omega

#print axioms auoCount
end Pairing.Work.Growth
