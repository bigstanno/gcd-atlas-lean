import ATGRange

namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

/-- A prime in this range is coprime to 158!, and a composite has
a prime divisor below 159 because 159^2 exceeds the upper endpoint. -/
private def avcTest (q : ℕ) : Bool := decide (Nat.gcd q (Nat.factorial 158) = 1)

private theorem avcTestIff {q : ℕ} (lo : 1582 ≤ q) (hi : q < 25000) :
    avcTest q = true ↔ q.Prime := by
  rw [avcTest,decide_eq_true_eq]
  change q.Coprime (Nat.factorial 158) ↔ q.Prime
  constructor
  · intro h
    have p := (Nat.coprime_factorial_iff (by omega : q ≠ 1)).mp h
    by_contra bad
    have sq := Nat.minFac_sq_le_self (by omega : 0 < q) bad
    have large : 159 ≤ q.minFac := by omega
    nlinarith
  · exact fun h => h.coprime_factorial_of_lt (by omega)

private def avcLength (s n : ℕ) := ((List.range' s n).filter avcTest).length

private theorem avcSplit (s m n : ℕ) :
    avcLength s (m+n) = avcLength s m + avcLength (s+m) n := by
  rw [avcLength,← List.range'_append_1,List.filter_append,List.length_append]
  rfl

private theorem avcBlock0 : avcLength 1582 2000 = 252 := by decide +kernel
private theorem avcBlock1 : avcLength 3582 2000 = 236 := by decide +kernel
private theorem avcBlock2 : avcLength 5582 2000 = 225 := by decide +kernel
private theorem avcBlock3 : avcLength 7582 2000 = 221 := by decide +kernel
private theorem avcBlock4 : avcLength 9582 2000 = 210 := by decide +kernel
private theorem avcBlock5 : avcLength 11582 2000 = 213 := by decide +kernel
private theorem avcBlock6 : avcLength 13582 2000 = 211 := by decide +kernel
private theorem avcBlock7 : avcLength 15582 2000 = 205 := by decide +kernel
private theorem avcBlock8 : avcLength 17582 2000 = 199 := by decide +kernel
private theorem avcBlock9 : avcLength 19582 2000 = 201 := by decide +kernel
private theorem avcBlock10 : avcLength 21582 2000 = 201 := by decide +kernel
private theorem avcBlock11 : avcLength 23582 1418 = 139 := by decide +kernel

private theorem avcAsCard (s n : ℕ) :
    ((List.range' s n).filter avcTest).toFinset.card = avcLength s n := by
  have nodup : (List.range' s n).Nodup := by
    rw [List.range'_eq_map_range]
    exact List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
  rw [List.toFinset_card_of_nodup (nodup.filter _)]
  rfl

attribute [local irreducible] avcLength

private theorem avcCombine {s m t n a b c d : ℕ} (u : avcLength s m = a)
    (v : avcLength t n = b) (p : s+m=t) (q : m+n=c) (r : a+b=d) :
    avcLength s c = d := by
  rw [← q,avcSplit,p,u,v,r]

private theorem avcJoin10 : avcLength 21582 3418 = 340 :=
  avcCombine avcBlock10 avcBlock11 rfl rfl rfl

private theorem avcJoin9 : avcLength 19582 5418 = 541 :=
  avcCombine avcBlock9 avcJoin10 rfl rfl rfl

private theorem avcJoin8 : avcLength 17582 7418 = 740 :=
  avcCombine avcBlock8 avcJoin9 rfl rfl rfl

private theorem avcJoin7 : avcLength 15582 9418 = 945 :=
  avcCombine avcBlock7 avcJoin8 rfl rfl rfl

private theorem avcJoin6 : avcLength 13582 11418 = 1156 :=
  avcCombine avcBlock6 avcJoin7 rfl rfl rfl

private theorem avcJoin5 : avcLength 11582 13418 = 1369 :=
  avcCombine avcBlock5 avcJoin6 rfl rfl rfl

private theorem avcJoin4 : avcLength 9582 15418 = 1579 :=
  avcCombine avcBlock4 avcJoin5 rfl rfl rfl

private theorem avcJoin3 : avcLength 7582 17418 = 1800 :=
  avcCombine avcBlock3 avcJoin4 rfl rfl rfl

private theorem avcJoin2 : avcLength 5582 19418 = 2025 :=
  avcCombine avcBlock2 avcJoin3 rfl rfl rfl

private theorem avcJoin1 : avcLength 3582 21418 = 2261 :=
  avcCombine avcBlock1 avcJoin2 rfl rfl rfl

private theorem avcJoin0 : avcLength 1582 23418 = 2513 :=
  avcCombine avcBlock0 avcJoin1 rfl rfl rfl

/-- Remaining large-q part of the p = 3 family below the AV cutoff. -/
theorem avCensus : ((Ico 1582 25000).filter Nat.Prime).card = 2513 := by
  have h : (Ico 1582 25000).filter Nat.Prime =
      ((List.range' 1582 23418).filter avcTest).toFinset := by
    ext q
    rw [mem_filter,mem_Ico,List.mem_toFinset,List.mem_filter,List.mem_range']
    simp only [one_mul]
    constructor
    · rintro ⟨⟨lo,hi⟩,hp⟩
      exact ⟨⟨q-1582,by omega,by omega⟩,(avcTestIff lo hi).mpr hp⟩
    · rintro ⟨⟨i,h,rfl⟩,test⟩
      exact ⟨⟨by omega,by omega⟩,(avcTestIff (by omega) (by omega)).mp test⟩
  rw [h,avcAsCard,avcJoin0]

theorem avCensusFixed :
    ((atgQs 3).filter (fun q => 6*q < 150000)).card = 2513 := by
  have eq : (atgQs 3).filter (fun q => 6*q < 150000) =
      (Ico 1582 25000).filter Nat.Prime := by
    ext q
    rw [mem_filter,atgQMem le_rfl,mem_filter,mem_Ico]
    grind
  rw [eq,avCensus]

#print axioms avCensus
#print axioms avCensusFixed

/-- The other p=3 cases between 182 and 150000 have 31 ≤ q < 1582. -/
theorem avCensusShort : ((Ico 31 1582).filter Nat.Prime).card = 239 := by
  have cut : (asfPrimes 31).card = 9 := by decide +kernel
  have sub : asfPrimes 31 ⊆ asfPrimes 1582 := by
    intro q h
    rw [asfMem] at h ⊢
    exact ⟨by omega,h.2⟩
  have eq : (Ico 31 1582).filter Nat.Prime = asfPrimes 1582 \ asfPrimes 31 := by
    ext q
    rw [mem_filter,mem_Ico,mem_sdiff,asfMem,asfMem]
    grind
  rw [eq,card_sdiff_of_subset sub,atgCount,cut]

/-- All p=3 candidates still to check between the two verified size ranges. -/
theorem avCensusAll : ((Ico 31 25000).filter Nat.Prime).card = 2752 := by
  have eq : (Ico 31 25000).filter Nat.Prime =
      (Ico 31 1582).filter Nat.Prime ∪ (Ico 1582 25000).filter Nat.Prime := by
    ext q
    simp only [mem_union,mem_filter,mem_Ico]
    grind
  have sep : Disjoint ((Ico 31 1582).filter Nat.Prime) ((Ico 1582 25000).filter Nat.Prime) := by
    rw [disjoint_left]
    intro i l h
    have u := (mem_Ico.mp (mem_filter.mp l).1).2
    exact u.not_ge (mem_Ico.mp (mem_filter.mp h).1).1
  rw [eq,card_union_of_disjoint sep,avCensusShort,avCensus]

#print axioms avCensusShort
#print axioms avCensusAll
end Pairing.Work.Growth


