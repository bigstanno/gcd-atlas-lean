import AVBFactor
import AVBLimit

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

/-- Closed form for the ordinary mass. The two local factors account for
the prime divisors of 6. The zeta arguments are real. -/
def avbClosed : ℝ :=
  9 * ((riemannZeta ((4/3:ℝ):ℂ)).re / (riemannZeta 2).re) * avbE 2 * avbE 3

private theorem avbStepThree (d : ℕ) :
    (3:ℝ)^2 * (avbF (3*d) * avbB 2 (3*d) ^ 2) =
      (avbP 3 - 1) * (avbF d * avbB 2 d ^ 2) +
        (if 3 ∣ d then avbF d * avbB 2 d ^ 2 else 0) := by
  have e : avbB 2 (3*d) = avbB 2 d := by
    simp [avbB,Nat.prime_two.dvd_mul,show ¬ (2:ℕ) ∣ 3 by decide]
  have r := avbFRule Nat.prime_three d
  rw [Nat.cast_ofNat] at r
  rw [e,← mul_assoc,r]
  split <;> ring

/-- The Jordan series is exactly 9 ζ(4/3)/ζ(2) times E₂ E₃. -/
theorem avbExact : avbLimit = avbClosed := by
  have two := avbFactor Nat.prime_two avbFSummable (avbFRule Nat.prime_two)
  have three := avbFactor Nat.prime_three two.summable (by
    intro d
    rw [Nat.cast_ofNat]
    exact avbStepThree d)
  have eq (d : ℕ) : afJ (1/3) d * (3 * avbA d / d)^2 =
      9 * (avbF d * avbB 2 d ^ 2 * avbB 3 d ^ 2) := by
    rcases eq_or_ne d 0 with rfl|hd
    · simp [avbF]
    rw [avbF,avbAProduct (Nat.pos_of_ne_zero hd)]
    ring
  unfold avbLimit avbClosed
  simp_rw [eq]
  rw [tsum_mul_left,three.tsum_eq,two.tsum_eq,avbFZeta,
    avbZEq (by norm_num : (1:ℝ) < 4/3),avbZEq (by norm_num : (1:ℝ) < 2),
    Complex.ofReal_ofNat]
  ring

theorem avbClosedShares :
    let C := atObs 6 (1/3)
    let S := fun q => atObs (6*q) (1/3)
    Tendsto (fun q => C / S q) primeFilter (𝓝 (C / (C + avbClosed))) ∧
    Tendsto (fun q => aufOrdinary q (1/3) / S q) primeFilter
      (𝓝 (avbClosed / (C + avbClosed))) ∧
    Tendsto (fun q => (aufRetained q (1/3) - C) / S q) primeFilter (𝓝 0) := by
  rw [← avbExact]
  exact avbShares

/-- For p=3, one third gives a unique interior limiting copy share. -/
theorem avbCoexistence :
    let C := atObs 6 (1/3)
    let t := C / (C + avbClosed)
    0 < t ∧ t < 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      |C / atObs (6*q) (1/3) - t| < ε := by
  rw [← avbExact]
  exact avbCoexist

#print axioms avbExact
#print axioms avbClosedShares
#print axioms avbCoexistence
end Pairing.Work.Growth
