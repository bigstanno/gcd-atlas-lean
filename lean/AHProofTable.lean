import AFFinal

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1200000

/-- The divisor mask with the incoming leg included if v is true. -/
def ahVec (d : ℕ) (v : Bool) (i : ℕ) : ℝ :=
  if d ∣ (i+1) then
    (((if v then (i+1)*aaDen i 101 else i+1 : ℕ) : ℝ)⁻¹) ^ (15/16:ℝ)
  else 0

def ahCross (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range 101, f i)^2 - ∑ i ∈ range 101, f i^2

def ahMu : ℝ := aeAvg (acPairs 101) (aeV (15/16))

private theorem ahSum (f : ℕ → ℝ) :
    (∑ k ∈ acPairs 101, f k.1 * f k.2) = ahCross f := by
  have off (i j : Fin 101) : Study03.off (fun i j : Fin 101 => f i * f j) i j =
      f i * f j - (if i=j then f i ^ 2 else 0) := by
    by_cases h : i=j <;> simp [Study03.off,h,sq]
  rw [aeSum (fun i j : Fin 101 => f i * f j)]
  simp only [Study03.total,off,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    ← mul_sum,← sum_mul]
  rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun i => f i ^ 2),ahCross,sq]

private theorem ahKernel (i j : ℕ) :
    Arrival.kernel (15/16) i j = ((aaDen i j : ℝ)⁻¹) ^ (15/16:ℝ) := by
  have dv : (Nat.gcd (i+1) (j+1))^2 ∣ (i+1)*(j+1) := by
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel dv
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [Halves.power,Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]

private theorem ahMask (d : ℕ) (k : Fin 101 × Fin 101) :
    afMask (15/16) d k = ahVec d false k.1 * ahVec d false k.2 := by
  by_cases h : d ∣ k.1.val+1
  · by_cases g : d ∣ k.2.val+1
    · simp only [afMask,ahVec,h,g,and_self,ite_true,Bool.false_eq_true,ite_false,
        Arrival.size,Nat.cast_add,Nat.cast_one]
      rw [Real.mul_rpow (by positivity) (by positivity),mul_inv,
        Real.inv_rpow (by positivity),Real.inv_rpow (by positivity)]
    · simp [afMask,ahVec,g]
  · simp [afMask,ahVec,h]

private theorem ahLeg (d i : ℕ) :
    ahVec d true i = ahVec d false i * Arrival.kernel (15/16) i 101 := by
  by_cases h : d ∣ i+1
  · simp only [ahVec,h,ite_true,Bool.false_eq_true,ite_false,Nat.cast_mul,ahKernel]
    rw [mul_inv,Real.mul_rpow (by positivity) (by positivity)]
  · simp [ahVec,h]

/-- Two one-dimensional tables replace the sum over ordered distinct pairs. -/
theorem ahPart (d : ℕ) :
    afPart 101 (15/16) d =
      afJ (15/16) d * (ahCross (ahVec d true) - ahMu * ahCross (ahVec d false)) := by
  rw [afPart,← ahSum,← ahSum,mul_sum _ _ ahMu,← sum_sub_distrib]
  apply congrArg (fun x : ℝ => afJ (15/16) d * x)
  apply sum_congr rfl
  intro k _
  rw [ahMask,ahLeg,ahLeg,aeV,ahMu]
  exact (show ∀ a b c d e : ℝ, a*b*(c*d-e)=a*c*(b*d)-e*(a*b) by intros; ring) _ _ _ _ _

theorem ahMuEq :
    ahMu = ahCross (fun i => ((aaDen i 101:ℝ)⁻¹) ^ (15/16:ℝ)) / (101*100) := by
  rw [ahMu,aeAvg,aeCard,← ahSum]
  simp only [aeV,ahKernel]
  rw [show ((101:ℕ):ℝ)*(((101:ℕ):ℝ)-1)=101*100 by norm_num]

#print axioms ahPart
#print axioms ahMuEq
end Pairing.Work.Growth
