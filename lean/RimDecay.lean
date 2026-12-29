import CutDecay
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma rm (p : Pair) (m : ℕ) : p ∈ rim m ↔ p ∈ box m ∧ m < p.1+p.2 := by
  simp [rim,cut];tauto
lemma rimBound (m : ℕ) : ∑ p ∈ rim m, pot p ≤ 2*harmonic 1 m / size m := by
  let row (i : ℕ) := (Finset.range (i+1)).image fun j => (i+1,m-j)
  have sub : rim m ⊆ (Finset.range m).biUnion row := by
    rintro ⟨a,b⟩ hp
    rw [rm,box_mem] at hp
    exact Finset.mem_biUnion.mpr ⟨a-1,Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨m-b,Finset.mem_range.mpr (by omega),by apply Prod.ext <;> dsimp <;> omega⟩⟩
  have dj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) row := by
    intro i _ j _ ne
    rw [Function.onFun,Finset.disjoint_left]
    simp only [row,Finset.mem_image]
    rintro _ ⟨a,_,rfl⟩ ⟨b,_,h⟩
    simp at h;omega
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold pot;positivity)) ?_
  rw [Finset.sum_biUnion dj]
  have h : 2*harmonic 1 m / size m =
      ∑ i ∈ Finset.range m, (powN i 1+powN (m-1-i) 1)/size m := by
    rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_range_reflect (fun i => powN i 1) m,two_mul];rfl
  rw [h]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  unfold row
  rw [Finset.sum_image]
  · have d : 0 < (m-i:ℕ) := by omega
    have e : size (m-1-i) = ↑(m-i:ℕ) := by rw [← castSize];congr 1;omega
    have a : size m = size i + ↑(m-i:ℕ) := by rw [← castSize,← castSize,← Nat.cast_add];congr 1;omega
    refine le_trans (b:=∑ _j ∈ Finset.range (i+1), 1/(size i^2*↑(m-i:ℕ))) ?_ ?_
    · refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      unfold pot
      dsimp only
      rw [castSize]
      exact one_div_le_one_div_of_le (by have := sizePos i;positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (sq_nonneg _))
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,castSize,inverse,inverse,e,a]
      have := sizePos i
      apply le_of_eq
      field_simp;ring
  · intro j hj k hk he
    simp only [Finset.mem_coe,Finset.mem_range] at hj hk
    simp at he
    omega
lemma rimLim : Tendsto (fun m => ∑ p ∈ rim m, pot p) atTop (𝓝 0) := by
  have h := hTiny.const_mul 2
  simp only [mul_zero,← mul_div_assoc] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m => Finset.sum_nonneg fun p _ => by unfold pot;positivity) rimBound

lemma swapRim (m : ℕ) : ∑ p ∈ rim m, pot p.swap = ∑ p ∈ rim m, pot p := by
  apply Finset.sum_nbij' Prod.swap Prod.swap
  all_goals simp [rm,box_mem,Nat.coprime_comm,add_comm]
  all_goals grind
end Study03
