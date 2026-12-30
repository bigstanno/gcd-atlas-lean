import AYScore
noncomputable section
namespace Seven
open Pairing.Board PrimeEndpoint.Switch Real

/-- Bound even the positive parts of the variance-discarding estimates. -/
theorem budget {a : ℝ} (ha : 0 < a) :
    max 0 (loss2 a) + max 0 (loss3 a) < (5/8) * unit a := by
  rcases max_choice (0:ℝ) (loss2 a) with u|u <;>
    rcases max_choice (0:ℝ) (loss3 a) with v|v <;> rw [u,v]
  · linarith only [gap00 ha]
  · linarith only [gap01 ha]
  · linarith only [gap10 ha]
  · linarith only [gap11 ha]

theorem lossBound2 {a : ℝ} (ha : 0 < a) : -term2 a ≤ loss2 a := by
  have e : term2 a + loss2 a = 20 * (1-atom a 2^2) * atom a 2^2 *
      ((atom a 2 - atom a 3)^2 + (atom a 2 - atom a 2*atom a 3)^2 +
        (atom a 3 - atom a 2*atom a 3)^2) := by
    simp only [term2,loss2,expand3,atomTwo,atomOne]
    ring
  have hp : 0 < atom a 2 := by unfold atom; positivity
  have lt : atom a 2 < 1 := rpow_lt_one (by norm_num) (by norm_num) ha
  have h1 : 0 < 1-atom a 2^2 := by nlinarith
  have h : 0 ≤ term2 a + loss2 a := by rw [e]; positivity
  linarith

theorem lossBound3 (a : ℝ) : -term3 a = loss3 a := by
  simp only [term3,loss3,expand2,atomTwo,atomOne]
  ring

/-- Total negative contributions strictly consume less than 5/8 of the d=1 contribution. -/
theorem negativeLoss {a : ℝ} (ha : 0 < a) :
    max 0 (-term2 a) + max 0 (-term3 a) < (5/8) * unit a := by
  rw [lossBound3]
  exact lt_of_le_of_lt (add_le_add_left (max_le_max le_rfl (lossBound2 ha)) _) (budget ha)

theorem scoreSeven {a : ℝ} (ha : 0 < a) : 1 < nScore a 7 := by
  have h : 0 < unit a + term2 a + term3 a := by
    linarith only [gap00 ha, negativeLoss ha, le_max_right (0:ℝ) (-term2 a), le_max_right (0:ℝ) (-term3 a)]
  have w : 0 < atom a 7 := by unfold atom; positivity
  have b := mul_pos (pow_pos w 2) h
  rw [← original] at b
  rw [above (by decide : 4 ≤ 7) a]
  norm_num
  linarith only [b]

#print axioms budget
#print axioms negativeLoss
#print axioms scoreSeven
end Seven
