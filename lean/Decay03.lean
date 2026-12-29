import NumDecay
import DenDecay
import Classification03
import Study14
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

theorem decay : Tendsto (fun p : ℕ => Real.log p * Study03.ratio (2*p))
    PrimeAtlas.primeFilter (𝓝 (103/40*zetaPos 2)) := by
  have t := (numLim.div denLim (by norm_num)).comp PrimeAtlas.shift
  rw [show 103/8*zetaPos 2/5=103/40*zetaPos 2 by ring] at t
  apply t.congr'
  filter_upwards [(eventually_ge_atTop 1).filter_mono
    (show PrimeAtlas.primeFilter ≤ atTop from inf_le_left)] with p hp
  let q := p-1
  have a : 2*p-1 = M q := by unfold M q;omega
  have b : (M q:ℝ)-1=2*(q:ℝ) := by unfold M;push_cast;ring
  have c : lg q = Real.log p := by rw [lg,← castSize,show q+1=p by omega]
  have d : 0 < Arrival.norm 1 q := by unfold Arrival.norm;rw [Real.rpow_one];exact pow_pos (sizePos _) _
  rw [Function.comp_apply,Study03.ratio,a,expected,b]
  change Arrival.norm 1 q * Q 1 q / (Arrival.norm 1 q * E 1 q / lg q) =
    Real.log p * (Q 1 q / E 1 q)
  rw [c,div_div_eq_mul_div, mul_right_comm, mul_assoc, mul_div_mul_left _ _ d.ne']
  ring

theorem toZero : Tendsto (fun p : ℕ => Study03.ratio (2*p)) PrimeAtlas.primeFilter (𝓝 0) := by
  have l := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left
    (show PrimeAtlas.primeFilter ≤ atTop from inf_le_left)
  apply (decay.div_atTop l).congr'
  filter_upwards [l.eventually (eventually_gt_atTop 0)] with p hp
  exact mul_div_cancel_left₀ _ (show 0<Real.log p from hp).ne'
#print axioms decay
#print axioms toZero
end Study03
