import AATable

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 4800000
set_option maxRecDepth 60000

def aaFirst (l : List ℕ) (x : ℝ) :=
  (l.map fun d : ℕ => max (x-Real.log (d:ℝ)) 0).sum

def aaLin (x : ℝ) := 136 * aaFirst aaObs x - aaFirst aaNull x

theorem aaObsBounds : ∀ d ∈ aaObs, 36 ≤ d ∧ d ≤ 15824484 := by
  have h : aaObs.all (fun d => decide (36 ≤ d ∧ d ≤ 15824484)) = true := by decide +kernel
  simpa using h

theorem aaNullBounds : ∀ d ∈ aaNull, 12 ≤ d ∧ d ≤ 19476288 := by
  have edges : ∀ e ∈ aaEdges, 2 ≤ e ∧ e ≤ 272 := by
    have h : aaEdges.all (fun d => decide (2 ≤ d ∧ d ≤ 272)) = true := by decide +kernel
    simpa using h
  have legs : ∀ b ∈ aaLegs, 6 ≤ b ∧ b ≤ 71604 := by
    have h : aaLegs.all (fun d => decide (6 ≤ d ∧ d ≤ 71604)) = true := by decide +kernel
    simpa using h
  intro d hd
  obtain ⟨e,he,hh⟩ := List.mem_flatMap.mp hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
  exact ⟨Nat.mul_le_mul (edges e he).1 (legs b hb).1,
    Nat.mul_le_mul (edges e he).2 (legs b hb).2⟩

theorem aaWitnesses : 12 ∈ aaNull ∧ 19476288 ∈ aaNull := by
  have product {a b : ℕ} (ha : a ∈ aaEdges) (hb : b ∈ aaLegs) : a*b ∈ aaNull :=
    List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  exact ⟨product (a:=2) (b:=6) (by decide +kernel) (by decide +kernel),
    product (a:=272) (b:=71604) (by decide +kernel) (by decide +kernel)⟩

theorem aaCounts : aaObs.count 36 = 4 ∧
    (aaNull.filter (fun d => decide (d < 128))).length = 313 := by decide +kernel

theorem aaFacts :
    (∀ d ∈ aaObs, 36 ≤ d) ∧ 4 ≤ aaObs.count 36 ∧
    (aaNull.filter (fun d => decide (d < 128))).length ≤ 544 ∧
    (∀ d ∈ aaObs, d ≤ 2^25) ∧ (∀ d ∈ aaNull, d ≤ 2^25) := by
  exact ⟨fun d hd => (aaObsBounds d hd).1,aaCounts.1.ge,
    aaCounts.2.trans_le (by decide),
    fun d hd => (aaObsBounds d hd).2.trans (by decide),
    fun d hd => (aaNullBounds d hd).2.trans (by decide)⟩


attribute [local irreducible] aaObs aaNull aaPairs aaEdges aaLegs

/-- Equality of first log moments and of total multiplicities lets us reverse
    the hinges. Only denominators exceeding exp x then contribute. -/
theorem aaLinFlip (x : ℝ) : aaLin x =
    136 * (aaObs.map fun d : ℕ => max (Real.log (d:ℝ)-x) 0).sum -
      (aaNull.map fun d : ℕ => max (Real.log (d:ℝ)-x) 0).sum := by
  have flip (l : List ℕ) :
      aaFirst l x = (l.map fun d : ℕ => max (Real.log (d:ℝ)-x) 0).sum +
        (l.length:ℝ)*x - (l.map fun d : ℕ => Real.log (d:ℝ)).sum := by
    unfold aaFirst
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      rcases le_total x (Real.log (d:ℝ)) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
        linarith only [ih]
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
        linarith only [ih]
  rw [aaLin,flip,flip,aaLengths.1,aaLengths.2]
  push_cast
  linarith only [aaLogBalance]

private theorem aaAbsent (f : ℕ → ℝ) (none : ∀ d ∈ aaObs, f d ≤ 0)
    {e : ℕ} (he : e ∈ aaNull) (hit : 0 < f e) :
    136 * (aaObs.map fun d => max (f d) 0).sum -
      (aaNull.map fun d => max (f d) 0).sum < 0 := by
  have zero (l : List ℕ) (hz : ∀ d ∈ l, f d ≤ 0) : (l.map fun d => max (f d) 0).sum = 0 := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons,List.sum_cons,max_eq_right (hz d (by simp)),
        ih (fun i hi => hz i (List.mem_cons_of_mem _ hi)),add_zero]
  have nn (l : List ℕ) : 0 ≤ (l.map fun d => max (f d) 0).sum := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons,List.sum_cons]
      exact add_nonneg (le_max_right _ _) ih
  have pos (l : List ℕ) (mem : e ∈ l) : 0 < (l.map fun d => max (f d) 0).sum := by
    induction l with
    | nil => simp at mem
    | cons d l ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with eq | m
      · subst d
        exact add_pos_of_pos_of_nonneg (hit.trans_le (le_max_left _ _)) (nn _)
      · exact add_pos_of_nonneg_of_pos (le_max_right _ _) (ih m)
  rw [zero aaObs none,mul_zero,zero_sub]
  exact neg_neg_of_pos (pos aaNull he)

/-- The lower tail already sees an independent product with denominator 12. -/
theorem aaLin24 : aaLin (Real.log 24) < 0 := by
  unfold aaLin aaFirst
  refine aaAbsent (e:=12) (fun d : ℕ => Real.log 24 - Real.log (d:ℝ)) ?_ aaWitnesses.1 ?_
  · intro d hd
    have h := (aaObsBounds d hd).1
    exact sub_nonpos.mpr (Real.log_le_log (by norm_num)
      (by exact_mod_cast (show 24 ≤ d by omega)))
  · exact sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))

/-- Beyond every observed denominator a null denominator still remains. -/
theorem aaLin16000000 : aaLin (Real.log 16000000) < 0 := by
  rw [aaLinFlip]
  refine aaAbsent (e:=19476288) (fun d : ℕ => Real.log (d:ℝ) - Real.log 16000000) ?_ aaWitnesses.2 ?_
  · intro d hd
    have h := (aaObsBounds d hd).2
    have dp := aaPos.1 d hd
    exact sub_nonpos.mpr (Real.log_le_log (by positivity)
      (by exact_mod_cast (show d ≤ 16000000 by omega)))
  · exact sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))

#print axioms aaLinFlip
#print axioms aaLin24
#print axioms aaLin16000000
#print axioms aaObsBounds
#print axioms aaNullBounds
#print axioms aaWitnesses
#print axioms aaCounts
#print axioms aaFacts
end Pairing.Work.Growth
