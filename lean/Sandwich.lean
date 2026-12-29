import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
namespace Shift
noncomputable section
set_option maxHeartbeats 2500000
variable {x z e P D K : ℝ}

def shift (P x z e K : ℝ) := (P^3/K)*(1-e*z/x)-1/P
lemma central (hP : 128≤P) (hk : 5.94 ≤ K) (hd : 0≤D) (du : D≤1)
    (hx : |P^4*(x-1)| ≤ 1)
    (hz : -3 ≤ P^4*(1-z)-P*D ∧ P^4*(1-z)-P*D ≤ 1)
    (he : 0 ≤ P^4*(1-e) ∧ P^4*(1-e) ≤ 20)
    (zp : 0≤z) (zu : z≤1) :
    D/K-2/P < shift P x z e K ∧ shift P x z e K < D/K+3/P := by
  have pp : 0<P := by linarith
  have kp : 0<K := by linarith
  have big : 1000 < P^4 := by nlinarith [show 128^4 ≤ P^4 from pow_le_pow_left₀ (by norm_num) hP 4]
  have lo : 0.99 < x := by
    apply (mul_lt_mul_iff_right₀ (show 0<P^4 by positivity)).mp
    linarith [(abs_le.mp hx).1]
  have xp : 0<x := by linarith
  have small : P*D ≤ P^4 := by
    have power : P≤P^4 := by nlinarith [pow_le_pow_right₀ (by linarith : 1≤P) (show 1≤4 by decide)]
    exact (mul_le_of_le_one_right pp.le du).trans power
  have dx : |P*D*(x-1)|≤1 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤P*D)]
    refine (mul_le_mul_of_nonneg_right small (abs_nonneg _)).trans ?_
    rwa [← abs_of_pos (show 0<P^4 by positivity),← abs_mul]
  have er : 0≤P^4*(1-e)*z ∧ P^4*(1-e)*z≤20 :=
    ⟨mul_nonneg he.1 zp,(mul_le_of_le_one_right he.1 zu).trans he.2⟩
  have strength : 5.8 < K*x := by nlinarith
  unfold shift
  constructor <;> field_simp <;>
    linarith only [strength,(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp dx).1,
      (abs_le.mp dx).2,er.1,er.2,hz.1,hz.2]
#print axioms central
end
end Shift
