import AUFBound
import ZEdgeRoot
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n i j q : ℕ} {a : ℝ}

/-- Moving away from the half-power bound on an edge costs at most
the ratio from its minimum possible weight. -/
private theorem aufInter {x y : ℝ} (xy : y^(-(2:ℝ)) ≤ x) (yp : 0 < y)
    (xp : 0 < x) (xs : x ≤ 1) (a : ℝ) :
    x^(2*a) ≤ Real.sqrt x * (1 + y^(1-4*a)) := by
  rw [Real.sqrt_eq_rpow]
  rcases le_total (1/2:ℝ) (2*a) with h|h
  · exact (Real.rpow_le_rpow_of_exponent_ge xp xs h).trans
      (le_mul_of_one_le_right (by positivity) (by simp only [le_add_iff_nonneg_right]; positivity))
  have z := Real.rpow_le_rpow_of_nonpos (by positivity) xy
    (show 2*a-1/2 ≤ 0 by linarith)
  rw [← Real.rpow_mul yp.le,show -(2:ℝ)*(2*a-1/2) = 1-4*a by ring] at z
  calc
    _ = x^(1/2:ℝ) * x^(2*a-1/2) := by rw [← Real.rpow_add xp]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (z.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

def aufRate (q : ℕ) (a : ℝ) :=
  18 * (1 + (↑(6*q:ℕ):ℝ)^(1-4*a)) / Real.sqrt (6*q:ℕ)

/-- The same estimate handles either of the two links at the ordinary label. -/
theorem aufSquare (hq : q.Prime) (hi : i < 6*q) (hy : q ∣ i+1)
    (hj : j < 6*q) (nd : ¬ q ∣ j+1) (a : ℝ) :
    (Arrival.kernel a i j)^2 ≤ aufRate q a * (Real.sqrt ((j:ℝ)+1))⁻¹ := by
  let n := 6*q
  have np : 0 < n := by unfold n; have := hq.pos; omega
  obtain ⟨k,hk⟩ := hy
  have cp : Nat.Coprime (j+1) q := (hq.coprime_iff_not_dvd.mpr nd).symm
  have gd : Nat.gcd (i+1) (j+1) ≤ 6 := by
    have kl : k ≤ 6 := by
      apply Nat.le_of_mul_le_mul_left _ hq.pos
      rw [Nat.mul_comm q 6]
      omega
    have kp : 0 < k := by by_contra! e; rw [show k=0 by omega,mul_zero] at hk; omega
    rw [hk,Nat.gcd_comm,cp.symm.gcd_mul_left_cancel_right,Nat.gcd_comm]
    exact (Nat.gcd_le_left _ kp).trans kl
  have ip : q ≤ i+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨k,hk⟩
  have ni : (n:ℝ) ≤ 6*Arrival.size i := by
    rw [← Arrival.castSize]
    exact_mod_cast (show n ≤ 6*(i+1) by unfold n; omega)
  have g : (Nat.gcd (i+1) (j+1):ℝ) ≤ 6 := by exact_mod_cast gd
  have z : Real.sqrt (Arrival.kernel 1 i j) ≤ 18 / Real.sqrt n * (Real.sqrt ((j:ℝ)+1))⁻¹ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [Study03.kernelValue, mul_pow,div_pow,inv_pow,
        Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
        ← div_eq_mul_inv,div_div,div_le_div_iff₀
        (mul_pos (Arrival.sizePos i) (Arrival.sizePos j)) (by positivity)]
    rw [show Arrival.size j = (j:ℝ)+1 by rfl,← mul_assoc]
    have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) g 2) ni
      (Nat.cast_nonneg _) (by positivity)
    have u : (Nat.gcd (i+1) (j+1):ℝ)^2 * n ≤ 18^2 * Arrival.size i :=
      by linarith only [hh,Arrival.sizePos i]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right u (by positivity)
  obtain ⟨lo,up⟩ := aufKernel (by norm_num : (0:ℝ) ≤ 1) hi hj
  rw [mul_one] at lo
  rw [Halves.power a,← Real.rpow_mul_natCast (Study03.kn _ _).le,Nat.cast_ofNat,mul_comm a]
  refine (aufInter lo (by positivity) (Study03.kn _ _) up a).trans
    ((mul_le_mul_of_nonneg_right z (by positivity)).trans (le_of_eq ?_))
  unfold aufRate n
  ring

#print axioms aufSquare
end Pairing.Work.Growth
