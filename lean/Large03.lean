import Num03
import Lower
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma diagBound (q : ℕ) :
    sumTo (diag 1) q ≤ (sumTo (base 1) q)^2 := by
  let B := base 1
  have nn (i : ℕ) : 0 ≤ B i := by unfold B base par weight powN; split <;> positivity
  change (∑ i ∈ Finset.range (M q), B i ^ 2) ≤ (∑ i ∈ Finset.range (M q), B i)^2
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=B) (fun j _ => nn j) hi) (nn i)

lemma baseLower (q : ℕ) (hq : 511 ≤ q) :
    31/2 ≤ sumTo (base 1) q := by
  have e : sumTo (base 1) q = harmonic 1 (M q) + 3/2 * harmonic 1 q := by
    unfold base par
    rw [paritySum]
    norm_num [weight,Real.rpow_neg,Real.rpow_two]
  rw [e]
  have a := (Hbig 5).trans (Hmono (show 8*2^5 ≤ q by omega))
  have b := (Hbig 6).trans (Hmono (show 8*2^6 ≤ M q by unfold M;omega))
  norm_num at a b
  linarith

lemma normalizedCross {q : ℕ} (hp : Nat.Prime (q+1)) (hq : 511 ≤ q) :
    77/5 ≤ cross (M q) (scaled 1 q) / (2*(q:ℝ)) := by
  rw [crossIdentity 1 hp (by omega), Real.rpow_one, inverse]
  have qr : (511:ℝ) ≤ q := by exact_mod_cast hq
  have b : (size q)⁻¹ ≤ 1/10 := by
    rw [← one_div,div_le_div_iff₀ (sizePos q) (by norm_num)]
    unfold size
    linarith
  have a : (q:ℝ) ≤ size q - (size q)⁻¹ := by unfold size at *; linarith
  have t : 77/5 ≤ sumTo (base 1) q - (size q)⁻¹ := by linarith [baseLower q hq]
  rw [le_div_iff₀ (by positivity : 0 < 2*(q:ℝ))]
  nlinarith [diagBound q, mul_le_mul a t (by norm_num) (by linarith)]

theorem denominator_gt {q : ℕ} (hp : Nat.Prime (q+1)) (hq : 511 ≤ q) :
    22 < norm 1 q * E 1 q := by
  rw [normE]
  have h : 1023 ≤ M q := by unfold M;omega
  have c : (1023:ℝ) ≤ M q := by exact_mod_cast h
  have d : 10/(M q:ℝ) ≤ 1/100 := by rw [div_le_iff₀ (by positivity)]; linarith
  have l : 29/20 ≤ edges 1 (M q) / (M q:ℝ) := by linarith [mean_lower (M q) h]
  exact lt_of_lt_of_le (by norm_num : (22:ℝ) < 29/20*(77/5))
    (mul_le_mul l (normalizedCross hp hq) (by norm_num) (by linarith))

theorem large_twice_prime {q : ℕ} (hp : Nat.Prime (q+1)) (hq : 511 ≤ q) :
    Q 1 q < E 1 q := by
  have s : 0 < norm 1 q := by unfold Arrival.norm; exact pow_pos (by rw [Real.rpow_one]; exact sizePos _) _
  exact (mul_lt_mul_iff_right₀ s).mp ((numerator_lt hp).trans (denominator_gt hp hq))

#print axioms large_twice_prime
end Study03

