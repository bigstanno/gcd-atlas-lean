import AVBSeries
import Actual

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

/-- The ordinary mass at the coexistence exponent, along all primes q. -/
theorem avbOrdinary :
    Tendsto (fun q => aufOrdinary q (1/3)) primeFilter (𝓝 avbLimit) := by
  refine (avbSeries.mono_left (show primeFilter ≤ atTop from inf_le_left)).congr' ?_
  rw [primeFilter,EventuallyEq,eventually_inf_principal]
  exact Eventually.of_forall (fun _ hq => (avbExpansion hq).symm)

theorem avbLimitPos : 0 < avbLimit := by
  have : primeFilter.NeBot := Pairing.Work.live
  have lo : (1:ℝ)/2 ≤ avbLimit :=
    ge_of_tendsto avbOrdinary
      (((eventually_ge_atTop 5).mono fun _ h => audOrdinary h).filter_mono
        (show primeFilter ≤ atTop from inf_le_left))
  exact lt_of_lt_of_le (by norm_num) lo

theorem avbRetained :
    Tendsto (fun q => aufRetained q (1/3)) primeFilter (𝓝 (atObs 6 (1/3))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨Q,r⟩ := audMixedLimit he
  rw [primeFilter,eventually_inf_principal,eventually_atTop]
  refine ⟨Q,fun q h hq => ?_⟩
  obtain ⟨l,u⟩ := r q hq h (1/3) le_rfl
  rw [Real.dist_eq,abs_of_nonneg l]
  exact u

theorem avbTotal :
    Tendsto (fun q => atObs (6*q) (1/3)) primeFilter (𝓝 (atObs 6 (1/3) + avbLimit)) := by
  refine (avbRetained.add avbOrdinary).congr' ?_
  rw [primeFilter,EventuallyEq,eventually_inf_principal,eventually_atTop]
  exact ⟨5,fun _ h _ => (add_comm _ _).trans (audSplit h).2.2.2⟩

/-- Shares of the five-label copy and the pairs avoiding it. The mixed
pairs vanish in both absolute and relative mass. -/
theorem avbShares :
    let C := atObs 6 (1/3)
    let S := fun q => atObs (6*q) (1/3)
    Tendsto (fun q => C / S q) primeFilter (𝓝 (C / (C + avbLimit))) ∧
    Tendsto (fun q => aufOrdinary q (1/3) / S q) primeFilter
      (𝓝 (avbLimit / (C + avbLimit))) ∧
    Tendsto (fun q => (aufRetained q (1/3) - C) / S q) primeFilter (𝓝 0) := by
  intro C S
  have pos : 0 < C := lt_of_lt_of_le (by norm_num) audCopy
  have ne := (add_pos pos avbLimitPos).ne'
  refine ⟨tendsto_const_nhds.div avbTotal ne,avbOrdinary.div avbTotal ne,?_⟩
  have h := (avbRetained.sub_const (atObs 6 (1/3))).div avbTotal ne
  rw [sub_self,zero_div] at h
  exact h

/-- Quantified formulation for the observed copy share, with explicit
normalization and a strictly interior limiting value. -/
theorem avbCoexist :
    let C := atObs 6 (1/3)
    let t := C / (C + avbLimit)
    0 < t ∧ t < 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      |C / atObs (6*q) (1/3) - t| < ε := by
  intro C t
  have pos : 0 < C := lt_of_lt_of_le (by norm_num) audCopy
  have sp := add_pos pos avbLimitPos
  refine ⟨div_pos pos sp,(div_lt_one sp).mpr (lt_add_of_pos_right _ avbLimitPos),?_⟩
  intro ε he
  have h := Metric.tendsto_nhds.mp avbShares.1 ε he
  rw [primeFilter,eventually_inf_principal,eventually_atTop] at h
  obtain ⟨Q,r⟩ := h
  exact ⟨Q,fun q hq l => by rw [← Real.dist_eq]; exact r q l hq⟩

#print axioms avbOrdinary
#print axioms avbLimitPos
#print axioms avbRetained
#print axioms avbTotal
#print axioms avbShares
#print axioms avbCoexist
end Pairing.Work.Growth
