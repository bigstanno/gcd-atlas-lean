import ANMiddle
import ANSize
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1700000
variable {n d : ℕ} {a : ℝ}

/-- At the label d·k, retain the gcd of k with the new label n.
This removes the additional common factors contributed by d itself. -/
def aoThin (n d : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  if d ∣ i+1 then ahPower n (2*a) i * (Nat.gcd ((i+1)/d) n : ℝ)^(2*a) else 0

theorem aoThinNonneg (n d : ℕ) (a : ℝ) (i : ℕ) : 0 ≤ aoThin n d a i := by
  unfold aoThin ahPower
  split <;> positivity

theorem aoThinHit (hd : 1 ≤ d) (n k : ℕ) {i : ℕ} (hk : i+1 = d*k) (a : ℝ) :
    aoThin n d a i = ahPower n (2*a) i * (Nat.gcd k n : ℝ)^(2*a) := by
  rw [aoThin, hk, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hd]

theorem aoThinExpand (hn : 4 ≤ n) (hd : 1 ≤ d) (ha : 0 < a) (i : ℕ) :
    aoThin n d a i = ∑ e ∈ n.divisors,
      afJ a e * (if d*e ∣ i+1 then ahPower n (2*a) i else 0) := by
  by_cases hit : d ∣ i+1
  · obtain ⟨k,hk⟩ := hit
    have kp : 0 < k := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at hk; omega)
    have gp := Nat.gcd_pos_of_pos_left n kp
    have ds : (Nat.gcd k n).divisors = n.divisors.filter (fun e => d*e ∣ i+1) := by
      ext e
      rw [Nat.mem_divisors,Nat.dvd_gcd_iff,mem_filter,Nat.mem_divisors,hk,
        Nat.mul_dvd_mul_iff_left hd]
      have np : n ≠ 0 := by omega
      simp only [gp.ne',np,ne_eq,not_false_eq_true,and_true]
      tauto
    rw [aoThinHit hd n k hk,← afJSum ha gp,ds,mul_sum,sum_filter]
    simp only [mul_ite,mul_zero,mul_comm (ahPower n (2*a) i)]
  · have no (e : ℕ) : ¬ d*e ∣ i+1 := fun h => hit (dvd_trans (dvd_mul_right _ _) h)
    simp [aoThin,no,hit]

theorem aoThinPoint (hd : 1 ≤ d) (ha : 0 < a) (i : ℕ) :
    aoThin n d a i ≤ ahL n d a (2*a) i ∧ aoThin n d a i ≤ anScale n d a := by
  by_cases hit : d ∣ i+1
  · obtain ⟨k,hk⟩ := hit
    have kp : 0 < k := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at hk; omega)
    rw [aoThinHit hd n k hk,anScale]
    have ip : 0 < (i:ℝ)+1 := by positivity
    have gr : (Nat.gcd k n : ℝ) ≤ k := by exact_mod_cast Nat.gcd_le_left n kp
    constructor
    · have gd : Nat.gcd k n ∣ Nat.gcd (i+1) n := by
        rw [hk]
        exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left k n) (dvd_mul_left _ _))
          (Nat.gcd_dvd_right k n)
      rw [ahL,ite_eq_left (show d ∣ i+1 from ⟨k,hk⟩)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_
        (by positivity)) (by unfold ahPower; positivity)
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n (Nat.succ_pos i)) gd
    · unfold ahPower
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have dp : (0:ℝ) < d := by exact_mod_cast hd
      have h : (i:ℝ)+1 = (d:ℝ)*k := by exact_mod_cast hk
      rw [div_mul_eq_mul_div,div_le_div_iff₀ ip dp,h]
      linarith only [mul_le_mul_of_nonneg_left gr (show 0 ≤ (n:ℝ)*d by positivity)]
  · simp only [aoThin,ahL,hit,ite_false,anScale]
    exact ⟨le_rfl,by positivity⟩

/-- The off-diagonal sum on the thinned line is exactly the g=1 representative. -/
theorem aoThinScale (hd : 1 ≤ d) (n : ℕ) (a : ℝ) :
    ahQ n (aoThin n d a) = (anScale n d a)^2 * anZ n ((n-1)/d) 1 a := by
  rw [anReindex hd _ (by intro i h; simp [aoThin,h])]
  have e : (fun i => aoThin n d a (d*(i+1)-1)) =
      fun i => anScale n d a * anLine n 1 a i := by
    funext i
    have dp : 1 ≤ d*(i+1) := Nat.mul_pos hd (Nat.succ_pos i)
    rw [aoThinHit hd n (i+1) (Nat.sub_add_cancel dp),anPower hd,
      anLine,one_mul,anScale,mul_assoc]
  rw [e,anQScale,anZ]

theorem aoThinGain (hd : 1 ≤ d) (n : ℕ) (a : ℝ) :
    anScale n d a * anGain n ((n-1)/d) 1 d a =
      ahQ n (aoThin n d a) - ahV n a * ahQ n (ahX n d a) := by
  rw [aoThinScale hd,anXScale hd,anGain]
  ring

#print axioms aoThinGain
end Pairing.Work.Growth
