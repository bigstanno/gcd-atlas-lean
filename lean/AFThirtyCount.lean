import AFThirty
noncomputable section
namespace Pairing.Work.Growth
open Finset Equiv
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

def afDistinct := (afP.map afO).dedup

theorem afDistinctEq : acXs 29 = afDistinct.toFinset := by
  ext y
  rw [List.mem_toFinset,afDistinct,List.mem_dedup,List.mem_map]
  constructor
  · exact afOfX
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,_,hh⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
    have ji : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,Ne.symm ji⟩,(acSquareExact 29 i j).symm⟩

theorem afCount30 : (acXs 29).card = 116 ∧
    ((acXs 29).filter (fun y => 144 < y ∧ y < 400400100)).card = 112 := by
  have n : afDistinct.Nodup := List.nodup_dedup _
  have f : afDistinct.toFinset.filter (fun y => 144 < y ∧ y < 400400100) =
      (afDistinct.filter fun y => decide (144 < y ∧ y < 400400100)).toFinset := by
    ext y; simp
  rw [afDistinctEq,f,List.toFinset_card_of_nodup n,List.toFinset_card_of_nodup (n.filter _)]
  decide +kernel

#print axioms afCount30
end Pairing.Work.Growth
