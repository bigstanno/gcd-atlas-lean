import AVSLog
import AVSSign
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem shift {r b : ℝ} (rlo : 1/2 ≤ r) (rhi : r ≤ 1) (ab : a ≤ b) :
    0 ≤ r^a - r^b ∧ r^a - r^b ≤ (b-a)*r^a := by
  have rp : 0 < r := by linarith
  have low : -1 ≤ Real.log r := by
    refine le_trans ?_ (avsLogLower rp)
    rw [le_sub_comm,div_le_iff₀ rp]
    linarith
  have up := Real.log_le_sub_one_of_pos (show 0 < r^(b-a) by positivity)
  rw [Real.log_rpow rp] at up
  have c : 1-r^(b-a) ≤ b-a := by
    linarith only [up,mul_le_mul_of_nonneg_left low (sub_nonneg.mpr ab)]
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge rp rhi ab),?_⟩
  have t := mul_le_mul_of_nonneg_right c (show 0 ≤ r^a by positivity)
  rw [sub_mul,one_mul,← Real.rpow_add rp,sub_add_cancel] at t
  exact t

theorem avsTransfer {P b : ℝ} (p3 : 3 ≤ P) (ha : 2 ≤ a)
    (small : 576*P^2*((2:ℝ)/3)^a < 1)
    (pos : 0 < (b-a)*Real.log P)
    (bound : (b-a)*Real.log P ≤ 6*((2:ℝ)/3)^a)
    (error : |(b-a)*Real.log P - (2/3*((2:ℝ)/3)^a + 5/2*((1:ℝ)/2)^a)| ≤
        (288*P^2 + 60)*((4:ℝ)/9)^a) :
    0 < b-a ∧ b-a ≤ 12*((2:ℝ)/3)^a ∧ b-a ≤ 18*((2:ℝ)/3)^b ∧
      |a - (b - (2/3*((2:ℝ)/3)^b + 5/2*((1:ℝ)/2)^b)/Real.log P)| ≤
        675*P^2*((4:ℝ)/9)^b/Real.log P := by
  have base := avsLogBase p3
  have lp : 0 < Real.log P := by linarith
  have d := pos_of_mul_pos_left pos lp.le
  have ab := (sub_pos.mp d).le
  have short : b-a ≤ 12*((2:ℝ)/3)^a := by
    linarith only [mul_le_mul_of_nonneg_left base d.le,bound]
  have t : 0 < ((2:ℝ)/3)^a := by positivity
  have tiny : b ≤ a+1 := by
    have e := mul_le_mul_of_nonneg_right (by nlinarith : 12 ≤ 576*P^2) t.le
    linarith only [e,short,small]
  have close : ((2:ℝ)/3)^a ≤ 3/2*((2:ℝ)/3)^b := by
    have r := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<2/3)
      (by norm_num) tiny
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2/3),Real.rpow_one] at r
    linarith
  refine ⟨d,short,by linarith only [short,close],?_⟩
  have close2 : ((4:ℝ)/9)^a ≤ 9/4*((4:ℝ)/9)^b := by
    rw [avsSquare,avsSquare]
    linarith only [mul_self_le_mul_self t.le close]
  have sq : 0 ≤ ((4:ℝ)/9)^a := by positivity
  have old := shift (by norm_num : (1:ℝ)/2 ≤ 2/3) (by norm_num) ab
  have inc := shift (le_refl ((1:ℝ)/2)) (by norm_num) ab
  have s : (b-a)*((2:ℝ)/3)^a ≤ 12*((4:ℝ)/9)^a := by
    rw [avsSquare]
    linarith only [mul_le_mul_of_nonneg_right short t.le]
  have i : (b-a)*((1:ℝ)/2)^a ≤ 12*((4:ℝ)/9)^a :=
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num)
      (by norm_num) (by linarith)) d.le) s
  have gap : (288*P^2+60)*((4:ℝ)/9)^a + 38*((4:ℝ)/9)^a ≤
      675*P^2*((4:ℝ)/9)^b := by
    have r := mul_le_mul_of_nonneg_right (by nlinarith : 288*P^2 + 60 + 38 ≤ 300*P^2) sq
    have u := mul_le_mul_of_nonneg_left close2 (show 0 ≤ 300*P^2 by positivity)
    linarith only [r,u]
  rw [abs_le,neg_div',div_le_iff₀ lp,le_div_iff₀ lp,sub_mul,sub_mul,div_mul_cancel₀ _ lp.ne']
  obtain ⟨lo,hi⟩ := abs_le.mp error
  constructor <;> linarith only [lo,hi,gap,s,i,old.1,old.2,inc.1,inc.2,sq]

#print axioms avsTransfer
end Pairing.Work.Growth
