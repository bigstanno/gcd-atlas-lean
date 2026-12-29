import AVBUMixed
import AVBUUpper

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

/-- The prefactor in the exact conversion from mass deficit to share error. -/
def avbuScale (q : ℕ) :=
  let C := atObs 6 (1/3)
  C / (atObs (6*q) (1/3) * (C + avbClosed))

theorem avbuScaleLimit :
    let C := atObs 6 (1/3)
    0 < C / (C + avbClosed)^2 ∧
    Tendsto avbuScale primeFilter (𝓝 (C / (C + avbClosed)^2)) := by
  intro C
  have c : 0 < C := lt_of_lt_of_le (by norm_num) audCopy
  have l : 0 < avbClosed := avbExact ▸ avbLimitPos
  have t := avbTotal
  rw [avbExact] at t
  rw [sq]
  exact ⟨by positivity,tendsto_const_nhds.div (t.mul_const (C + avbClosed)) (by positivity)⟩

/-- A two-sided error estimate for the actual copy share. -/
theorem avbuShareRate (hq : q.Prime) (hq5 : 5 ≤ q) :
    let n := (↑(6*q:ℕ):ℝ)
    let C := atObs 6 (1/3)
    let e := C / atObs (6*q) (1/3) - C / (C + avbClosed)
    avbuScale q * (6 * Real.log n / (n^(1/3:ℝ) * avbZ (5/3)) -
      (30:ℝ)^(5/3:ℝ) / n^(1/3:ℝ)) ≤ e ∧
    e ≤ avbuScale q * ((4644 * (1 + Real.log n) + 1296) / n^(1/3:ℝ)) := by
  intro n C e
  obtain ⟨o,c,y,s⟩ := audSplit hq5
  have sp : 0 < atObs (6*q) (1/3) := by linarith only [o,c,y,s]
  have cp : 0 < C := by unfold C; linarith only [c]
  have lp : 0 < avbClosed := avbExact ▸ avbLimitPos
  have ap : 0 < avbuScale q := by
    change 0 < C / (atObs (6*q) (1/3) * (C + avbClosed))
    positivity
  have eq : e = avbuScale q * ((avbClosed - aufOrdinary q (1/3)) -
      (aufRetained q (1/3) - C)) := by
    have h : (avbClosed - aufOrdinary q (1/3)) - (aufRetained q (1/3) - C) =
        C + avbClosed - atObs (6*q) (1/3) := by linarith only [s]
    rw [h]
    change C / atObs (6*q) (1/3) - C / (C + avbClosed) =
      C / (atObs (6*q) (1/3) * (C + avbClosed)) * _
    field_simp
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub (avbLogGap hq).2 (avbuMixed hq)) ap.le,
    mul_le_mul_of_nonneg_left ((sub_le_self _ (sub_nonneg.mpr y)).trans (avbuUpper hq)) ap.le⟩

#print axioms avbuScaleLimit
#print axioms avbuShareRate
end Pairing.Work.Growth
