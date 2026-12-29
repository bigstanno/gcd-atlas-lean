import AVCountJoin

namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

/-- On the target interval each composite has a factor at most 912.
A prime there is larger than every factor of 912!. -/
private theorem avCountIff {q : ℕ} (lo : 25000 ≤ q) (hi : q < 833334) :
    avCountTest q = true ↔ q.Prime := by
  rw [avCountTest,avCountDEq,decide_eq_true_eq]
  change q.Coprime (Nat.factorial 912) ↔ q.Prime
  constructor
  · intro h
    have p := (Nat.coprime_factorial_iff (by omega : q ≠ 1)).mp h
    by_contra bad
    have sq := Nat.minFac_sq_le_self (by omega : 0 < q) bad
    have large : 913 ≤ q.minFac := by omega
    nlinarith
  · exact fun h => h.coprime_factorial_of_lt (by omega)

private theorem avCountCard (s n : ℕ) :
    ((List.range' s n 2).filter avCountTest).toFinset.card = avCountLen s n := by
  have nodup : (List.range' s n 2).Nodup := by
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      rw [List.range',List.nodup_cons]
      refine ⟨?_,ih _⟩
      rw [List.mem_range']
      omega
  rw [List.toFinset_card_of_nodup (nodup.filter _)]
  rfl

attribute [local irreducible] avCountLen

/-- Number of primes in the family interval covered by the new size bound. -/
theorem avCountNew : ((Ico 25000 833334).filter Nat.Prime).card = 63657 := by
  have h : (Ico 25000 833334).filter Nat.Prime =
      ((List.range' 25001 404167 2).filter avCountTest).toFinset := by
    ext q
    rw [mem_filter,mem_Ico,List.mem_toFinset,List.mem_filter,List.mem_range']
    constructor
    · rintro ⟨⟨lo,hi⟩,hp⟩
      obtain ⟨i,he⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨⟨i-12500,by omega,by omega⟩,(avCountIff lo hi).mpr hp⟩
    · rintro ⟨⟨i,h,rfl⟩,test⟩
      exact ⟨⟨by omega,by omega⟩,(avCountIff (by omega) (by omega)).mp test⟩
  rw [h,avCountCard,avCountLength]

theorem avCountCovered :
    ((atgQs 3).filter (fun q => 150000 ≤ 6*q)).card = 63657 := by
  have eq : (atgQs 3).filter (fun q => 150000 ≤ 6*q) =
      (Ico 25000 833334).filter Nat.Prime := by
    ext q
    rw [mem_filter,atgQMem le_rfl,mem_filter,mem_Ico]
    grind
  rw [eq,avCountNew]

theorem avCountFull : (atgQs 3).card = 66170 := by
  have split : atgQs 3 = ((atgQs 3).filter (fun q => 6*q < 150000)) ∪
      ((atgQs 3).filter (fun q => 150000 ≤ 6*q)) := by
    ext q
    simp only [mem_union,mem_filter]
    grind
  have sep : Disjoint ((atgQs 3).filter (fun q => 6*q < 150000))
      ((atgQs 3).filter (fun q => 150000 ≤ 6*q)) := by
    rw [disjoint_left]
    intro q l h
    exact (mem_filter.mp l).2.not_ge (mem_filter.mp h).2
  rw [split,card_union_of_disjoint sep,avCensusFixed,avCountCovered]

theorem avCountDiff :
    (atgQs 3).card - ((atgQs 3).filter (fun q => 6*q < 150000)).card = 63657 := by
  rw [avCountFull,avCensusFixed]

#print axioms avCountNew
#print axioms avCountCovered
#print axioms avCountFull
#print axioms avCountDiff
end Pairing.Work.Growth
