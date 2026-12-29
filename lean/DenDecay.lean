import MeanDecay
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma crossLim :
    Tendsto (fun q => cross (M q) (scaled 1 q) / size q / lg q) along (𝓝 5) := by
  have hs : 1/2 < (1:ℝ) := by norm_num
  have i := vanish zero_lt_one
  have v := vanish (by norm_num : 0<2*(1:ℝ))
  have t := (((baseAsym.pow 2).mul lgSmall).sub (((diagEndpoint hs).mul i).div_atTop lgTop)).add
    ((((tendsto_const_nhds (x := (1:ℝ))).sub v).const_mul 2).mul (baseAsym.sub (i.div_atTop lgTop)))
  norm_num at t
  apply (t.mono_left (show along ≤ atTop from inf_le_left)).congr'
  filter_upwards [primes, (lgTop.eventually (eventually_gt_atTop 0)).filter_mono
    (show along ≤ atTop from inf_le_left)] with q h hq
  rw [exactCross 1 h.1 h.2]
  norm_num [show powN q 0=1 by simp [powN]]
  rw [inverse]
  change 0 < lg q at hq
  have sp := sizePos q
  field_simp

lemma denLim : Tendsto (fun q => Arrival.norm 1 q * E 1 q / lg q) along (𝓝 5) := by
  have h : Tendsto (fun q : ℕ => size q / (2*(q:ℝ))) atTop (𝓝 (1/2)) := by
    have v := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have l := (((tendsto_const_nhds (x:=(1:ℝ))).add v).div_const 2)
    rw [add_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with q hq
    have p : (0:ℝ) < q := by positivity
    unfold size; field_simp
  have t := ((sharpMean.comp topM).mono_left (show along ≤ atTop from inf_le_left)).mul
    (crossLim.mul (h.mono_left (show along ≤ atTop from inf_le_left)))
  norm_num at t
  apply t.congr'
  filter_upwards with q
  rw [normE]
  have := sizePos q
  field_simp
#print axioms denLim
end Study03
