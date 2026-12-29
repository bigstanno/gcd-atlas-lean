import AOEnd
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

private theorem aoQRow (n : ℕ) (f : ℕ → ℝ) :
    ahQ n f = ∑ i ∈ range (n-1), f i *
      (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j) := by
  unfold ahQ Study03.pairs
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [eq_comm]

private theorem aoQHi {n : ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {c b : ℝ} (hc : 0 ≤ c) (h : c * (∑ i ∈ range (n-1), f i) ≤ b) :
    c^2 * ahQ n f ≤ b^2 := by
  have raw : ahQ n f ≤ (∑ i ∈ range (n-1), f i)^2 := by
    rw [aoQRow, sq, sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hf i)
    refine sum_le_sum fun j _ => ?_
    split
    · exact hf j
    · exact le_rfl
  refine (mul_le_mul_of_nonneg_left raw (sq_nonneg c)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc (sum_nonneg fun i _ => hf i)) h 2

private theorem aoLNonneg (n d : ℕ) (a s : ℝ) (i : ℕ) : 0 ≤ ahL n d a s i := by
  unfold ahL ahPower
  split <;> positivity

theorem aoXTop {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a)
    (au : a ≤ 1/2) : (d:ℝ)^2 * (1-a)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 := by
  have ua : a < 1 := by linarith
  rw [← mul_pow]
  refine aoQHi ?_ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ua.le)) (ahLineHi hn hd ha ua)
  intro i
  unfold ahX ahPower
  split <;> positivity

theorem aoVTop {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a) (au : a ≤ 1/2) :
    (1-a)^2 * ahQ n (ahL n 1 a a) ≤ ((n:ℝ)*ahB n a)^2 :=
  aoQHi (aoLNonneg _ _ _ _) (by linarith) (ahLHi hn ha (by linarith))


theorem aoScaledX (hd : 1 ≤ d) (n : ℕ) (a : ℝ) :
    ((n:ℝ)^a)^2 * anX ((n-1)/d) a = (d:ℝ)^(2*a)*ahQ n (ahX n d a) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [anXScale hd,anScale,Real.div_rpow (by positivity) dp.le,
    ← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,mul_comm a]
  field_simp

#print axioms aoXTop
#print axioms aoVTop
#print axioms aoScaledX
end Pairing.Work.Growth
