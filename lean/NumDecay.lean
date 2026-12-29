import ZDecay
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma numLim :
    Tendsto (fun q => Arrival.norm 1 q * Q 1 q) along (𝓝 (103/8*zetaPos 2)) := by
  have hs : 1/2 < (1:ℝ) := by norm_num
  have v := vanish (by norm_num : 0 < 2*(1:ℝ))
  have t := (((squareLimit (fullEndpoint hs)).comp topM).sub (diagEndpoint hs)).add
    ((((tendsto_const_nhds (x := (1:ℝ))).sub v).const_mul 2).mul ((wEndpoint hs).sub v))
  simp only [sub_zero,mul_one] at t
  have w1 : weight 1 = 4 := by norm_num [weight,Real.rpow_two]
  have u1 : u2 1 = 1/4 := by norm_num [u2,Real.rpow_neg,Real.rpow_two]
  have u4 : (2:ℝ)^(-4*(1:ℝ)) = 1/16 := by
    rw [mul_one,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have id : total 1 - diagVal 1 + 2*(zetaPos (2*1)+(weight 1-1)*u2 1*zetaPos (2*1)) =
      113/20 * ((zetaPos 2)^3 / zetaPos 4) - 5/4*zetaPos 2 := by
    unfold total diagVal R Atlas.ratio
    rw [w1,u1,u4,show (2:ℝ)^(-2*(1:ℝ)) = 1/4 from u1]
    simp only [mul_one]
    field_simp
    ring

  simp only [mul_one] at id
  have r := zRatio
  unfold R at r
  simp only [mul_one] at r
  have z : zetaPos 2 ^ 3 / zetaPos 4 = zetaPos 2*(5/2) := by
    rw [pow_succ',mul_div_assoc,r]
  rw [id,z,show 113/20*(zetaPos 2*(5/2))-5/4*zetaPos 2 = 103/8*zetaPos 2 by ring] at t
  apply (t.mono_left (show along ≤ atTop from inf_le_left)).congr'
  filter_upwards [primes] with q h
  rw [normQ,correction 1 h.1,off,(oldq h.1 h.2 1).2]
  norm_num
#print axioms numLim
end Study03
