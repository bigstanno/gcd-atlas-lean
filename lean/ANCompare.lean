import ANExact
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

theorem anLinePos (n g : ℕ) (a : ℝ) (i : ℕ) : 0 ≤ anLine n g a i := by
  unfold anLine ahPower
  positivity

theorem anZMon (n r : ℕ) (ap : 0 < a) (gp : 1 ≤ g) (dv : e ∣ g) :
    anZ n r e a ≤ anZ n r g a := by
  have point (i : ℕ) : anLine n e a i ≤ anLine n g a i := by
    have hg := Nat.gcd_pos_of_pos_left n (Nat.mul_pos gp (Nat.succ_pos i))
    have div : Nat.gcd (e*(i+1)) n ∣ Nat.gcd (g*(i+1)) n :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (mul_dvd_mul dv (dvd_refl (i+1)))) (Nat.gcd_dvd_right _ _)
    unfold anLine
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_of_dvd hg div) (by positivity))
      (by unfold ahPower; positivity)
  rw [anZ,anZ,ahQFin,ahQFin]
  exact sum_le_sum fun i _ => mul_le_mul (point _) (point _) (anLinePos ..) (anLinePos ..)

theorem anCompare {D h : ℕ} (ap : 0 < a) (hd : 1 ≤ d) (big : d ≤ D)
    (gp : 1 ≤ g) (dv : h ∣ g) :
    anGain n r h D a ≤ anGain n r g d a := by
  unfold anGain anScale
  refine sub_le_sub ?_ le_rfl
  exact mul_le_mul
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hd) (by exact_mod_cast big)) (by positivity))
    (anZMon _ _ ap gp dv) (ahQNonneg (anLinePos n h a)) (by positivity)

theorem anSign (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a) :
    afPart (n-1) a d < 0 ↔ anGain n ((n-1)/d) (Nat.gcd d n) d a < 0 := by
  have np : 0 < n := by omega
  have dp : 0 < d := hd
  have pos : 0 < anRate d a := div_pos (afJPos ap hd) (by positivity)
  have test {x y : ℝ} (hp : 0 < x) : x*y < 0 ↔ y < 0 := by
    constructor
    · exact fun h => lt_of_not_ge fun u => h.not_ge (mul_nonneg hp.le u)
    · exact mul_neg_of_pos_of_neg hp
  rw [← test (show 0 < ((n:ℝ)^a)^4 by positivity),anExact hn hd,test pos]

/-- Within a given size, a loss persists at every later index whose incoming gcd divides the original. -/
theorem anSuffix (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a) (le : d ≤ e)
    (same : (n-1)/e = (n-1)/d) (div : Nat.gcd e n ∣ Nat.gcd d n)
    (loss : afPart (n-1) a d < 0) : afPart (n-1) a e < 0 := by
  rw [anSign hn (hd.trans le) ap,same]
  exact (anCompare ap hd le (Nat.gcd_pos_of_pos_left _ hd) div).trans_lt
    ((anSign hn hd ap).mp loss)

theorem anRateCeil {D : ℕ} (hd : 2 ≤ d) (le : d ≤ D) (ap : 0 < a) :
    anRate d a ≤ 1 - 1/(D:ℝ)^(2*a) := by
  have dp : 0 < d := by omega
  have x := (alJordan ap dp).1
  rw [alCoef,ite_eq_right (show d ≠ 1 by omega)] at x
  refine (div_le_div_of_nonneg_right x (by positivity : (0:ℝ) ≤ (d:ℝ)^(2*a))).trans ?_
  rw [sub_div,div_self (by positivity)]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast le) (by positivity))) _

#print axioms anSuffix
#print axioms anRateCeil
end Pairing.Work.Growth
