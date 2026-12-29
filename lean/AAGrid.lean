import AABins

namespace Pairing.Work.Growth
set_option maxHeartbeats 5800000
set_option maxRecDepth 18000

private def aaGridBit (i : ℕ) : Bool :=
  Nat.blt (aaEval (Nat.add i 1) aaNullBins)
    (Nat.mul 136 (aaEval (Nat.sub i 1) aaObservedBins))

private theorem aaBatchSound {i d : ℕ} (ok : (List.range' d 18).all aaGridBit = true)
    (lo : d ≤ i) (hi : i < d+18) : aaGridBit i = true := by
  apply List.all_eq_true.mp ok
  exact List.mem_range'_1.mpr ⟨lo,hi⟩

private theorem aaSlice0 : (List.range' 56 18).all aaGridBit = true := by decide +kernel
private theorem aaSlice1 : (List.range' 74 18).all aaGridBit = true := by decide +kernel
private theorem aaSlice2 : (List.range' 92 18).all aaGridBit = true := by decide +kernel
private theorem aaSlice3 : (List.range' 110 18).all aaGridBit = true := by decide +kernel
private theorem aaSlice4 : (List.range' 128 18).all aaGridBit = true := by decide +kernel
private theorem aaSlice5 : (List.range' 146 18).all aaGridBit = true := by decide +kernel
private theorem aaSlice6 : (List.range' 164 18).all aaGridBit = true := by decide +kernel
private theorem aaSlice7 : (List.range' 182 18).all aaGridBit = true := by decide +kernel

/-- All 144 eighth-bit grid inequalities, with strict separation after
shifting the observed and shuffled arguments in opposite directions. -/
theorem aaGrid : ∀ i : ℕ, 56 ≤ i → i < 200 →
    aaSum aaNull (i+1) < 136 * aaSum aaObs (i-1) := by
  intro i lo hi
  have ok : aaGridBit i = true := by
    by_cases h0 : i < 74
    · exact aaBatchSound aaSlice0 (by omega) (by omega)
    by_cases h1 : i < 92
    · exact aaBatchSound aaSlice1 (by omega) (by omega)
    by_cases h2 : i < 110
    · exact aaBatchSound aaSlice2 (by omega) (by omega)
    by_cases h3 : i < 128
    · exact aaBatchSound aaSlice3 (by omega) (by omega)
    by_cases h4 : i < 146
    · exact aaBatchSound aaSlice4 (by omega) (by omega)
    by_cases h5 : i < 164
    · exact aaBatchSound aaSlice5 (by omega) (by omega)
    by_cases h6 : i < 182
    · exact aaBatchSound aaSlice6 (by omega) (by omega)
    exact aaBatchSound aaSlice7 (by omega) (by omega)
  rw [aaNullEval,aaObsEval]
  rw [aaGridBit,Nat.blt_eq] at ok
  exact ok

#print axioms aaGrid
end Pairing.Work.Growth
