import AFThirtyCert
noncomputable section
namespace Pairing.Work.Growth
open Finset Equiv
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

attribute [local irreducible] afP afPairs afE afL afO afObsBin afNullBin aaG afEval

theorem afPackedNull (r : Bool) (i : ℕ) :
    (afPairs.map fun a => i - afV r a).sum = afEval i (afNullBin r) := by
  have len : afPairs.length < 1048576 := by
    rw [afPairs,List.length_flatMap]
    simp only [List.length_map,afLen,List.map_const',List.sum_replicate,smul_eq_mul]
    decide
  have packed := afPacked (afPairs.map (afV r)) (by rwa [List.length_map]) i
  simp only [List.map_map,Function.comp_def] at packed
  rw [packed]
  congr 1
  rw [afPairs,afFlat,← afNullEq]
  simp only [List.map_map,Function.comp_def,afV,afPackTerm, Nat.pow_eq, pow_add,
    List.sum_map_mul_left,List.sum_map_mul_right]

theorem afPackedObs (r : Bool) (i : ℕ) :
    (afP.map fun a => i - afU r a).sum = afEval i (afObsBin r) := by
  have packed := afPacked (afP.map (afU r)) (by rw [List.length_map,afLen]; decide) i
  simp only [List.map_map,Function.comp_def] at packed
  rw [packed,afObsEq]

private theorem afSL {α : Type} (l : List α) (f : α → ℕ) (g : α → ℝ)
    (h : ∀ a ∈ l, (f a:ℝ)*aaStep ≤ g a) :
    (↑(l.map f).sum:ℝ)*aaStep ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
private theorem afSU {α : Type} (l : List α) (f : α → ℕ) (g : α → ℝ)
    (h : ∀ a ∈ l, g a ≤ (f a:ℝ)*aaStep) :
    (l.map g).sum ≤ (↑(l.map f).sum:ℝ)*aaStep := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem afPosOf (r : Bool) {i : ℕ} {x : ℝ} (lo : i * aaStep ≤ x)
    (up : x ≤ ((i:ℝ)+1)*aaStep) (hi : i ≤ 256) (check : afTry r i = true) :
    0 < aaG 29 x := by
  have o := afSL afP (fun a => afBot r i - afU r a)
    (fun a => afH r x (afO a)) (afOLo r lo up)
  have n := afSU afPairs (fun a => afTop r i - afV r a)
    (fun a => afH r x (afN a)) (afNHi r lo up hi)
  rw [afPackedObs] at o
  rw [afPackedNull] at n
  have h : (afEval (afTop r i) (afNullBin r) : ℝ) <
      812 * (afEval (afBot r i) (afObsBin r) : ℝ) := by
    unfold afTry at check
    exact_mod_cast Nat.lt_of_succ_le (Nat.ble_eq.mp check)
  rw [afTable r]
  linarith only [o,n,mul_lt_mul_of_pos_right h aaStepPos]

theorem afBand {i : ℕ} {x : ℝ} (lo : i * aaStep ≤ x)
    (up : x ≤ ((i:ℝ)+1)*aaStep) (lb : 62 ≤ i) (hi : i ≤ 224) : 0 < aaG 29 x := by
  have h := List.all_eq_true.mp afGrid (i-62) (List.mem_range.mpr (by omega))
  rw [show 62+(i-62) = i by omega,afThirtyTest,Bool.or_eq_true] at h
  rcases h with h|h
  · exact afPosOf false lo up (by omega) h
  · exact afPosOf true lo up (by omega) h

#print axioms afPackedNull
#print axioms afPackedObs
#print axioms afBand
end Pairing.Work.Growth
