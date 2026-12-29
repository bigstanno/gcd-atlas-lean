import Endpoint
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma step2 (n : ℕ) :
    powN (n+3) 2 ≤ 1/((n:ℝ)+7/2) - 1/((n:ℝ)+9/2) := by
  rw [show (2:ℝ)=2*1 by norm_num, ← square, inverse]
  unfold size
  push_cast
  field_simp
  nlinarith

lemma small2 (n : ℕ) :
    harmonic 2 (n+3) ≤ 1647/1000 - 1/((n:ℝ)+7/2) := by
  induction n with
  | zero =>
    unfold harmonic
    norm_num [Finset.sum_range_succ,Real.rpow_neg,Real.rpow_two]
  | succ n ih =>
    unfold harmonic at *
    rw [Finset.sum_range_succ]
    push_cast
    rw [show (n:ℝ)+1+7/2=n+9/2 by ring]
    have st := step2 n
    unfold powN at st
    push_cast at st
    linarith

lemma z2 : zetaPos 2 ≤ 1647/1000 := by
  have h : Tendsto (harmonic 2) atTop (𝓝 (zetaPos 2)) :=
    (seriesSum (by norm_num : (1:ℝ)<2)).hasSum.tendsto_sum_nat
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (small2 m).trans (sub_le_self _ (by positivity))

lemma z4 : 107/100 ≤ zetaPos 4 := by
  have h : HasSum (fun i => powN i 4) (zetaPos 4) :=
    (seriesSum (by norm_num : (1:ℝ)<4)).hasSum
  rw [← h.tsum_eq]
  refine le_trans ?_ (h.summable.sum_le_tsum (Finset.range 3) (fun i _ => (pos i _).le))
  have t (i : ℕ) : powN i 4 = ((size i)⁻¹ ^ 2)^2 := by
    rw [show (4:ℝ)=2*(2*1) by norm_num,← square,← square,inverse]
  norm_num [Finset.sum_range_succ,t,size]

lemma boundTotal :
    total 1 - diagVal 1 + 2*(zetaPos (2*1)+(weight 1-1)*u2 1*zetaPos (2*1)) < 22 := by
  have h4 := z4
  have h2 := z2
  have lo := (zeta_bounds (by norm_num : (1:ℝ)<2)).1
  have hp : 0 < zetaPos 4 := by linarith
  have x : (zetaPos 2)^2 ≤ (1647/1000:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) h2 _
  have f : (zetaPos 2)^3 / zetaPos 4 ≤ 51/20 * zetaPos 2 := by
    rw [div_le_iff₀ hp]
    have h : (zetaPos 2)^2 ≤ 51/20*zetaPos 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ zetaPos 2)]
  have w1 : weight 1 = 4 := by norm_num [weight,Real.rpow_two]
  have u1 : u2 1 = 1/4 := by norm_num [u2,Real.rpow_neg,Real.rpow_two]
  have u4 : (2:ℝ)^(-4*(1:ℝ)) = 1/16 := by
    rw [mul_one,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have id : total 1 - diagVal 1 + 2*(zetaPos (2*1)+(weight 1-1)*u2 1*zetaPos (2*1)) =
      113/20 * ((zetaPos 2)^3 / zetaPos 4) - 5/4*zetaPos 2 := by
    unfold total diagVal R ratio
    rw [w1,u1,u4,show (2:ℝ)^(-2*(1:ℝ)) = 1/4 from u1]
    simp only [mul_one]
    field_simp
    ring
  rw [id]
  linarith

lemma wn (i : ℕ) : 0 ≤ w 1 i := by
  unfold w par weight powN
  split <;> positivity

lemma envelope (q : ℕ) :
    quad 1 (M q) (w 1) + 2 * sumTo (w 1) q < 22 := by
  have hs : 1/2 < (1:ℝ) := by norm_num
  have lim := (((squareLimit (fullEndpoint hs)).comp topM).sub (diagEndpoint hs)).add
    ((wEndpoint hs).const_mul 2)
  refine lt_of_le_of_lt (ge_of_tendsto lim ?_) boundTotal
  filter_upwards [eventually_ge_atTop q] with k hk
  simp only [Function.comp_apply, ← off]
  have sub : Finset.range (M q) ⊆ Finset.range (M k) := Finset.range_mono (by unfold M;omega)
  have nn (i j : ℕ) : 0 ≤ (if i=j then (0:ℝ) else w 1 i*w 1 j*geom 1 i j) := by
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

theorem numerator_lt {q : ℕ} (hp : Nat.Prime (q+1)) : norm 1 q * Q 1 q < 22 := by
  rw [normQ,correction 1 hp]
  have h : w 1 q ≤ sumTo (w 1) q :=
    Finset.single_le_sum (f:=w 1) (fun i _ => wn i) (member q)
  linarith [envelope q, mul_nonneg (wn q) (sub_nonneg.mpr h), wn q]

#print axioms numerator_lt
end Study03


