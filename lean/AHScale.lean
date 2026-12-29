import AHQuad
import AHCriteria
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {n d : ℕ} {a : ℝ}

theorem ahQFin (n : ℕ) (f : ℕ → ℝ) :
    ahQ n f = ∑ k ∈ acPairs (n-1), f k.1 * f k.2 := by
  rw [aeSum (fun i j : Fin (n-1) => f i * f j)]
  exact (Study03.bridge (fun i j => f i * f j)).symm

theorem ahXeq (n d : ℕ) (a : ℝ) (i : ℕ) :
    ahX n d a i = (n:ℝ)^a * afSel a d i := by
  by_cases h : d ∣ i+1
  · simp only [ahX,h,ite_true,ahPower,afSel,Arrival.size]
    rw [Real.div_rpow (by positivity) (by positivity),div_eq_mul_inv]
  · simp [ahX,h,afSel]

theorem ahVeq (hn : 4 ≤ n) (a : ℝ) (i : ℕ) :
    ahL n 1 a a i = ((n:ℝ)^a)^2 * Arrival.kernel a i (n-1) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have sp : Arrival.size (n-1) = (n:ℝ) := by
    rw [← Arrival.castSize,Nat.sub_add_cancel (by omega)]
  have si := Arrival.sizePos i
  rw [ahL,ite_eq_left (one_dvd _),ahPower,Halves.power,Study03.kernelValue,sp,
    Nat.sub_add_cancel (by omega),Real.div_rpow (by positivity) (mul_pos si np).le,
    Real.mul_rpow si.le np.le,← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,
    Real.div_rpow np.le (by positivity)]
  have e : Arrival.size i = (i:ℝ)+1 := by simp [Arrival.size]
  rw [e]
  have hp := Real.rpow_pos_of_pos np a
  have ip := Real.rpow_pos_of_pos (show 0 < (i:ℝ)+1 by positivity) a
  field_simp

theorem ahYeq (hn : 4 ≤ n) (d : ℕ) (a : ℝ) (i : ℕ) :
    ahL n d a (2*a) i = ((n:ℝ)^a)^3 * (afSel a d i * Arrival.kernel a i (n-1)) := by
  have e : ahL n d a (2*a) i = ahX n d a i * ahL n 1 a a i := by
    by_cases h : d ∣ i+1
    · simp only [ahL,ahX,ahPower,h,one_dvd,ite_true]
      rw [two_mul a,Real.rpow_add (by have : 0 < n := (by omega); positivity)]
      ring
    · simp [ahL,h,ahX]
  rw [e,ahXeq,ahVeq hn]
  ring

def ahPop (n : ℕ) : ℝ := ((n:ℝ)-1)*((n:ℝ)-2)
def ahV (n : ℕ) (a : ℝ) := ahQ n (ahL n 1 a a) / ahPop n

theorem ahCard (hn : 4 ≤ n) : ((acPairs (n-1)).card:ℝ) = ahPop n := by
  rw [aeCard,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,ahPop]; ring

theorem ahVscale (hn : 4 ≤ n) (a : ℝ) :
    ahV n a = ((n:ℝ)^a)^4 * aeAvg (acPairs (n-1)) (aeV a) := by
  rw [ahV,ahQFin,aeAvg,ahCard hn,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [ahVeq hn,ahVeq hn,aeV]
  ring

theorem ahScale (hn : 4 ≤ n) (a : ℝ) (d : ℕ) :
    ((n:ℝ)^a)^6 * afPart (n-1) a d =
      afJ a d * (ahQ n (ahL n d a (2*a)) - ahV n a * ahQ n (ahX n d a)) := by
  rw [afPart,mul_left_comm _ (afJ a d),ahVscale hn,ahQFin,ahQFin]
  congr 1
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [ahYeq hn,ahYeq hn,ahXeq,ahXeq,aeV,afMaskEq]
  ring

#print axioms ahScale
end Pairing.Work.Growth
