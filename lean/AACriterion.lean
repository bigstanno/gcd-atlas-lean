import AAFlat
import AASquare
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

attribute [local irreducible] aaObs aaNull aaEdges aaLegs aaPairs nScore zGap

def AATest := ∀ i : ℕ, 56 ≤ i → i < 200 → aaSum aaNull (i+1) < 136 * aaSum aaObs (i-1)

theorem aaAfter128 (test : AATest) : ∀ x : ℝ, Real.log 128 ≤ x → 0 < aaDiff aaObs aaNull x :=
  aaFullTail aaPos.1 aaPos.2 (by rw [aaLengths.1,aaLengths.2])
    aaLogBalance aaFacts.2.2.2.1 aaFacts.2.2.2.2 test

theorem aaCutByTest (test : AATest) : ZOneCut 18 := by
  have scale (x : ℝ) : 68 * zGap 18 (-x) = aaDiff aaObs aaNull x := aaTable x
  obtain ⟨c,lo,hi⟩ := aaEarly aaObs aaNull aaFacts.1 aaPos.2 aaFacts.2.1
    aaFacts.2.2.1 (aaAfter128 test)
  refine ⟨-c,?_,?_⟩
  · intro t ht
    have h := hi (-t) (by linarith only [ht])
    rw [← scale,neg_neg] at h
    linarith only [h]
  · intro t ht
    have h := lo (-t) (by linarith only [ht])
    rw [← scale,neg_neg] at h
    linarith only [h]

theorem aaListDeriv (l : List ℕ) (x : ℝ) :
    HasDerivAt (aaH l) (2 * aaFirst l x) x := by
  change HasDerivAt (fun t => aaH l t) _ _
  induction l with
  | nil => simp [aaH,aaFirst]; exact hasDerivAt_const _ _
  | cons d l ih =>
    have h := (aaSquare (Real.log (d:ℝ)) x).add ih
    simpa only [aaH,aaFirst,List.map_cons,List.sum_cons,mul_add,Pi.add_def] using h

theorem aaSlope (x : ℝ) : HasDerivAt (aaDiff aaObs aaNull) (2*aaLin x) x := by
  have h := ((aaListDeriv aaObs x).const_mul (136:ℝ)).sub (aaListDeriv aaNull x)
  rw [show 2*aaLin x = 136*(2*aaFirst aaObs x) - 2*aaFirst aaNull x by unfold aaLin; ring]
  exact h

private theorem aaHZero (l : List ℕ) (h : ∀ d ∈ l, 24 ≤ d) : aaH l (Real.log 24) = 0 := by
  induction l with
  | nil => simp [aaH]
  | cons d l ih =>
    have a := Real.log_le_log (by norm_num : (0:ℝ) < 24)
      (show (24:ℝ) ≤ d by exact_mod_cast h d (by simp))
    have tail := ih fun k hk => h _ (List.mem_cons_of_mem _ hk)
    simp only [aaH,List.map_cons,List.sum_cons,max_eq_right (sub_nonpos.mpr a)] at tail ⊢
    rw [tail]; norm_num

theorem aaSignsByTest (test : AATest) :
    aaLin (Real.log 24) < 0 ∧
    (∃ x ∈ Set.Ioo (Real.log 24) (Real.log 128), 0 < aaLin x) ∧
    aaLin (Real.log 16000000) < 0 := by
  have start : aaDiff aaObs aaNull (Real.log 24) ≤ 0 := by
    have empty := aaHZero aaObs fun d hd => le_trans (by decide : 24 ≤ 36) (aaFacts.1 d hd)
    rw [aaDiff,empty,mul_zero]
    exact sub_nonpos.mpr (List.sum_nonneg (by
      intro y hy
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hy
      exact sq_nonneg _))
  have finish := aaAfter128 test _ le_rfl
  have ab := Real.log_lt_log (by norm_num : (0:ℝ) < 24) (by norm_num : (24:ℝ) < 128)
  have cont : Continuous (aaDiff aaObs aaNull) := continuous_iff_continuousAt.mpr
    (fun y => (aaSlope y).continuousAt)
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope _ (fun x => 2*aaLin x) ab cont.continuousOn
    (fun y _ => aaSlope y)
  have h := div_pos (sub_pos.mpr (start.trans_lt finish)) (sub_pos.mpr ab)
  rw [← eq] at h
  exact ⟨aaLin24,⟨c,hc,by linarith only [h]⟩,aaLin16000000⟩

#print axioms aaAfter128
#print axioms aaCutByTest
#print axioms aaListDeriv
#print axioms aaSlope
#print axioms aaSignsByTest
end Pairing.Work.Growth
