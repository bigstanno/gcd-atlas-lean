import HalfCore
import Endpoint
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 650000

lemma weight3 : weight s = 8 := by
  rw [weight,show 2*s=((3:ℕ):ℝ) by norm_num [s],Real.rpow_natCast];norm_num
lemma boundTotal :
    total s - diagVal s + 2*(zetaPos (2*s)+(weight s-1)*u2 s*zetaPos (2*s)) < 27 := by
  have h := zeta_bounds (by norm_num : (1:ℝ)<3)
  have a := (zeta_bounds (by norm_num : (1:ℝ)<6)).1
  have v : zetaPos 3 ≤ 3/2 := by linarith [h.2.2]
  have t : (zetaPos 3)^3 / zetaPos 6 ≤ 27/8 := by
    rw [div_le_iff₀ (by linarith : 0<zetaPos 6)]
    linarith [pow_le_pow_left₀ (by linarith [h.1]) v 3]
  have id : total s - diagVal s + 2*(zetaPos (2*s)+(weight s-1)*u2 s*zetaPos (2*s)) =
      737/72 * ((zetaPos 3)^3 / zetaPos 6) - 41/8*zetaPos 3 := by
    unfold Arrival.total diagVal R Atlas.ratio u2
    rw [weight3,neg_mul,neg_mul,show 2*s=((3:ℕ):ℝ) by norm_num [s],show 4*s=((6:ℕ):ℝ) by norm_num [s]]
    simp only [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    norm_num
    field_simp
    ring
  rw [id]
  have b : (zetaPos 3)^3 / zetaPos 6 ≤ 9/4 * zetaPos 3 := by
    rw [div_le_iff₀ (by linarith : 0<zetaPos 6)]
    have h3 := h.1
    have z := mul_le_mul_of_nonneg_left a (show 0 ≤ 9/4*zetaPos 3 by linarith)
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) v 2) (by linarith : 0≤zetaPos 3)]
  linarith
lemma wn (i : ℕ) : 0 ≤ w s i := by
  unfold w par weight powN
  split <;> positivity

lemma envelope (q : ℕ) :
    quad s (M q) (w s) + 2 * sumTo (w s) q < 27 := by
  have hs : 1/2 < s := by norm_num [s]
  have lim := (((squareLimit (fullEndpoint hs)).comp topM).sub (diagEndpoint hs)).add
    ((wEndpoint hs).const_mul 2)
  refine lt_of_le_of_lt (ge_of_tendsto lim ?_) boundTotal
  filter_upwards [eventually_ge_atTop q] with k hk
  simp only [Function.comp_apply, ← Arrival.off]
  have sub : Finset.range (M q) ⊆ Finset.range (M k) := Finset.range_mono (by unfold M;omega)
  have nn (i j : ℕ) : 0 ≤ (if i=j then (0:ℝ) else w s i*w s j*geom s i j) := by
    have hi := wn i
    have hj := wn j
    unfold geom
    split <;> positivity
  apply add_le_add
  · unfold quad
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => Finset.sum_nonneg (fun j _ => nn i j)))
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nn i j)
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => wn i)) (by norm_num)

theorem numerator_lt {q : ℕ} (hp : Nat.Prime (q+1)) : Arrival.norm s q * Q s q < 27 := by
  rw [normQ,correction s hp]
  have h : w s q ≤ sumTo (w s) q :=
    Finset.single_le_sum (f:=w s) (fun i _ => wn i) (member q)
  linarith [envelope q, mul_nonneg (wn q) (sub_nonneg.mpr h), wn q]

#print axioms numerator_lt
end Halves




