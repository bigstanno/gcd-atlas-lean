import ACFirstTable

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
attribute [local irreducible] aaG aaLin aaObs aaNull aaPairs aaEdges aaLegs
variable {x : ℝ}

private theorem acOff (l : List ℕ) (f : ℕ → ℝ) (off : ∀ d ∈ l, f d ≤ 0) :
    (l.map fun d => max (f d) 0).sum = 0 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons,List.sum_cons,max_eq_right (off d (by simp)),
      ih (fun i hi => off i (List.mem_cons_of_mem _ hi)),add_zero]

private theorem acHit (l : List ℕ) (f : ℕ → ℝ) {e : ℕ} (he : e ∈ l) (pos : 0 < f e) :
    0 < (l.map fun d => max (f d) 0).sum := by
  have nn (u : List ℕ) : 0 ≤ (u.map fun d => max (f d) 0).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    exact le_max_right _ _
  induction l with
  | nil => simp at he
  | cons d l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp he with eq | m
    · subst d
      exact add_pos_of_pos_of_nonneg (pos.trans_le (le_max_left _ _)) (nn _)
    · exact add_pos_of_nonneg_of_pos (le_max_right _ _) (ih m)

private theorem acLeftForm (hi : x ≤ Real.log 36) :
    68 * aaG 17 x = -(aaNull.map fun d : ℕ => max (x-Real.log (d:ℝ)) 0).sum := by
  rw [acLin,aaLin]
  unfold aaFirst
  have off := acOff aaObs (fun d : ℕ => x-Real.log (d:ℝ)) (fun d hd =>
    sub_nonpos.mpr (hi.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (aaObsBounds d hd).1))))
  rw [off, mul_zero, zero_sub]

private theorem acRightForm (lo : Real.log 15824484 ≤ x) :
    68 * aaG 17 x = -(aaNull.map fun d : ℕ => max (Real.log (d:ℝ)-x) 0).sum := by
  rw [acLin,aaLinFlip]
  have off := acOff aaObs (fun d : ℕ => Real.log (d:ℝ)-x) (fun d hd =>
    sub_nonpos.mpr (le_trans (Real.log_le_log (Nat.cast_pos.mpr (aaPos.1 d hd))
      (by exact_mod_cast (aaObsBounds d hd).2)) lo))
  rw [off,mul_zero,zero_sub]

theorem acLeft18 (lo : Real.log 12 < x) (hi : x ≤ Real.log 36) : aaG 17 x < 0 := by
  have hit := acHit aaNull (fun d : ℕ => x-Real.log (d:ℝ)) aaWitnesses.1
    (sub_pos.mpr (by norm_num; exact lo))
  linarith only [acLeftForm hi,hit]

theorem acRight18 (lo : Real.log 15824484 ≤ x) (hi : x < Real.log 19476288) :
    aaG 17 x < 0 := by
  have hit := acHit aaNull (fun d : ℕ => Real.log (d:ℝ)-x) aaWitnesses.2
    (sub_pos.mpr (by norm_num; exact hi))
  linarith only [acRightForm lo,hit]

theorem acFlatLeft18 (hx : x ≤ Real.log 12) : aaG 17 x = 0 := by
  have off := acOff aaNull (fun d : ℕ => x-Real.log (d:ℝ)) (fun d hd =>
    sub_nonpos.mpr (hx.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (aaNullBounds d hd).1))))
  have hi := hx.trans (Real.log_le_log (by norm_num) (by norm_num : (12:ℝ) ≤ 36))
  linarith only [acLeftForm hi,off]

theorem acFlatRight18 (hx : Real.log 19476288 ≤ x) : aaG 17 x = 0 := by
  have off := acOff aaNull (fun d : ℕ => Real.log (d:ℝ)-x) (fun d hd =>
    sub_nonpos.mpr (le_trans (Real.log_le_log (Nat.cast_pos.mpr (aaPos.2 d hd))
      (by exact_mod_cast (aaNullBounds d hd).2)) hx))
  have lo := le_trans (Real.log_le_log (by norm_num)
    (by norm_num : (15824484:ℝ) ≤ 19476288)) hx
  linarith only [acRightForm lo,off]

#print axioms acLeft18
#print axioms acRight18
#print axioms acFlatLeft18
#print axioms acFlatRight18
end Pairing.Work.Growth

