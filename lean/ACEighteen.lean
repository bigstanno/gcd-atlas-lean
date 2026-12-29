import ACGrid
import ACCriterion
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

attribute [local irreducible] aaG aaObs aaNull
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

theorem acObsRange18 {x : ℝ} (h : x ∈ acObsSet 17) :
    Real.log 36 ≤ x ∧ x ≤ Real.log 15824484 := by
  obtain ⟨d,hd,rfl⟩ := acObs18 h
  obtain ⟨a,b⟩ := aaObsBounds d hd
  have p := aaPos.1 d hd
  exact ⟨Real.log_le_log (by norm_num) (by exact_mod_cast a),
    Real.log_le_log (by positivity) (by exact_mod_cast b)⟩

theorem acSupport18 : ∀ d ∈ aaObs, d = 36 ∨ d = 15824484 ∨ 81 ≤ d ∧ d ≤ 11329956 := by
  have test : aaObs.all (fun d => decide (d = 36 ∨ d = 15824484 ∨ 81 ≤ d ∧ d ≤ 11329956)) = true :=
    by decide +kernel
  simpa using test

theorem acInnerBand : 50*aaStep ≤ Real.log 81 ∧ Real.log 11329956 ≤ 188*aaStep := by
  have a := (aaLogBox (d:=81) (by decide)).1
  have b := (aaLogBox (d:=11329956) (by decide)).2
  rw [show (81^8 : ℕ).log2 = 50 by decide +kernel] at a
  rw [show (11329956^8 : ℕ).log2 = 187 by decide +kernel] at b
  norm_num at a b
  exact ⟨a,b⟩

theorem acInterior18 {x : ℝ} (hx : x ∈ acObsSet 17)
    (lo : Real.log 36 < x) (hi : x < Real.log 15824484) : 0 < aaG 17 x := by
  obtain ⟨d,hd,rfl⟩ := acObs18 hx
  rcases acSupport18 d hd with a|b|⟨a,b⟩
  · subst d; norm_num at lo
  · subst d; norm_num at hi
  · have p := aaPos.1 d hd
    exact acBand18 (acInnerBand.1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast a)))
      ((Real.log_le_log (by positivity) (by exact_mod_cast b)).trans acInnerBand.2)

theorem acPassed18 : acInterior 17 := by
  rintro x hx ⟨a,ha,ax⟩ ⟨b,hb,xb⟩
  exact (acInterior18 hx ((acObsRange18 ha).1.trans_lt ax)
    (xb.trans_le (acObsRange18 hb).2)).le

theorem acNoFour18 : ¬ AAFour 17 := acNoFour acPassed18

theorem acNoWitness18 : ¬ acThree 17 :=
  fun h => acNoFour18 ((acPattern (p:=3) (q:=3) (by decide) (by decide) le_rfl le_rfl).mpr h)

#print axioms acInterior18
#print axioms acPassed18
#print axioms acNoFour18
#print axioms acNoWitness18
end Pairing.Work.Growth
