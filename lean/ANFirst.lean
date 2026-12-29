import ANBand
import ANLineSharp
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000

/-- At divisor 1 the sharpened endpoint and deletion losses together
consume less than 5.2 percent of the full comparison mass before squaring. -/
theorem anFirst {p q : ℕ} {a : ℝ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (size : 10^8 ≤ 2*(p*q)) (lo : 1/4 ≤ a) (hi : a ≤ 3/8) :
    let n := 2*(p*q)
    (948/1000:ℝ)^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)) := by
  intro n
  have hn : 4 ≤ n := by unfold n; omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (10:ℝ)^8 ≤ n := by exact_mod_cast size
  have root : 100 ≤ (n:ℝ)^(1-2*a) := by
    apply amRoot (by linarith) (by norm_num : (0:ℝ) ≤ 100) 1 4 (by decide)
    · rw [pow_one]
      linarith
    · push_cast
      linarith
  have cost : 100 * (n:ℝ)^(2*a) ≤ n := by
    refine (mul_le_mul_of_nonneg_right root (by positivity : 0 ≤ (n:ℝ)^(2*a))).trans_eq ?_
    rw [← Real.rpow_add np,sub_add_cancel,Real.rpow_one]
  have base : 6/5 ≤ ahB n a := anBase hp hq pg le lo hi
  have rates : (∑ e ∈ n.divisors, anRate e a) + (1-2*a) ≤ 17/3+1/2 :=
    add_le_add (anRateSum hp hq pg le lo hi) (by linarith)
  have bp : 0 < ahB n a := by linarith
  rw [amMass,← mul_pow]
  have bp' : 0 ≤ (948/1000:ℝ) * ((n:ℝ)*ahB n a) := by positivity
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => t^2) (max_eq_left bp').symm)) ?_
  refine anSquared ?_ (by linarith) ?_
  · intro i
    unfold ahL ahPower
    split <;> positivity
  intro j
  have row := anLineSharp hn (by decide : 1 ≤ 1) (by linarith : 0 < a) (by linarith) j
  simp only [Nat.cast_one,Real.one_rpow,mul_one,one_mul] at row
  linarith only [row,cost,np,mul_le_mul_of_nonneg_left base np.le,
    mul_le_mul_of_nonneg_right rates (show 0 ≤ (n:ℝ)^(2*a) by positivity)]

#print axioms anFirst
end Pairing.Work.Growth
