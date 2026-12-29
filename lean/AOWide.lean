import AOWideRate
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1900000

/-- A single interval certificate beyond 3/8, still using the g=1 representative. -/
theorem aoWideZone {p q d : ℕ} {a : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pg : 3 ≤ p) (le : p ≤ q) (hd : 1 ≤ d) (large : 400000*d ≤ 2*(p*q))
    (lo : 3/8 ≤ a) (hi : a ≤ 2/5) :
    0 < anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a := by
  have rates := aoWideRateSum hp hq pg le (by linarith : 0 < a) (by linarith)
  have base := aoWideBase hp hq lo
  refine aoThinBand (u:=3/8) (v:=16/25) (w:=643/1000)
    (m:=1) (r:=5) (z:=1319/100) hd (by omega) (by decide : 1 ≤ 400000) large rates
    (by norm_num : (0:ℝ) ≤ 4/3) base ?_ lo
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num
  linarith only [hi]

/-- At divisor 1 the sharpened endpoint and deletion losses together
consume less than 5.2 percent of the full comparison mass before squaring. -/
theorem aoWideFirst {p q : ℕ} {a : ℝ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (size : 10^10 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 2/5) :
    let n := 2*(p*q)
    (948/1000:ℝ)^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)) := by
  intro n
  have hn : 4 ≤ n := by unfold n; omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (10:ℝ)^10 ≤ n := by exact_mod_cast size
  have root : 100 ≤ (n:ℝ)^(1-2*a) := by
    apply amRoot (by linarith) (by norm_num : (0:ℝ) ≤ 100) 1 5 (by decide)
    · rw [pow_one]
      linarith
    · push_cast
      linarith
  have cost : 100 * (n:ℝ)^(2*a) ≤ n := by
    refine (mul_le_mul_of_nonneg_right root (by positivity : 0 ≤ (n:ℝ)^(2*a))).trans_eq ?_
    rw [← Real.rpow_add np,sub_add_cancel,Real.rpow_one]
  have base : 4/3 ≤ ahB n a := aoWideBase hp hq lo
  have rates : (∑ e ∈ n.divisors, anRate e a) + (1-2*a) ≤ 6+1/4 :=
    add_le_add (aoWideRateSum hp hq pg le (by linarith : 0 < a) (by linarith)) (by linarith)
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

#print axioms aoWideZone
#print axioms aoWideFirst
end Pairing.Work.Growth
