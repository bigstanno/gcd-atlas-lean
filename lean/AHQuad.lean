import AHLine

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1000000

def ahQ (n : ℕ) (f : ℕ → ℝ) := Study03.pairs (n-1) (fun i j => f i * f j)

def ahX (n d : ℕ) (a : ℝ) (i : ℕ) :=
  if d ∣ i+1 then ahPower n a i else 0

theorem ahQNonneg {n : ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ ahQ n f := by
  unfold ahQ Study03.pairs
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (hf i) (hf j)

private theorem ahQRow (n : ℕ) (f : ℕ → ℝ) :
    ahQ n f = ∑ i ∈ range (n-1), f i *
      (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j) := by
  unfold ahQ Study03.pairs
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [eq_comm]

private theorem ahQHi {n : ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {c b : ℝ} (hc : 0 ≤ c) (h : c * (∑ i ∈ range (n-1), f i) ≤ b) :
    c^2 * ahQ n f ≤ b^2 := by
  have raw : ahQ n f ≤ (∑ i ∈ range (n-1), f i)^2 := by
    rw [ahQRow, sq, sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hf i)
    refine sum_le_sum fun j _ => ?_
    split
    · exact hf j
    · exact le_rfl
  refine (mul_le_mul_of_nonneg_left raw (sq_nonneg c)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc (sum_nonneg fun i _ => hf i)) h 2

private theorem ahLNonneg (n d : ℕ) (a s : ℝ) (i : ℕ) : 0 ≤ ahL n d a s i := by
  unfold ahL ahPower
  split <;> positivity

theorem ahXHi {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a)
    (au : 2*a < 1) : (d:ℝ)^2 * (1-a)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 := by
  have ua : a < 1 := by linarith
  rw [← mul_pow]
  refine ahQHi ?_ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ua.le)) (ahLineHi hn hd ha ua)
  intro i
  unfold ahX ahPower
  split <;> positivity

theorem ahVHi {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a) (au : 2*a < 1) :
    (1-a)^2 * ahQ n (ahL n 1 a a) ≤ ((n:ℝ)*ahB n a)^2 :=
  ahQHi (ahLNonneg _ _ _ _) (by linarith) (ahLHi hn ha (by linarith))

/-- A row bound after deleting any single label also bounds the whole sum.
The positive part allows the estimate to be vacuous on short progressions. -/
private theorem ahQLo {n : ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {c b : ℝ} (hc : 0 ≤ c)
    (h : ∀ i : ℕ, b ≤ c * (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j)) :
    (max b 0)^2 ≤ c^2 * ahQ n f := by
  have row (i : ℕ) : max b 0 ≤ c * (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j) := by
    refine max_le (h i) (mul_nonneg hc (sum_nonneg fun j _ => ?_))
    split
    · exact le_rfl
    · exact hf j
  have all : max b 0 ≤ c * ∑ i ∈ range (n-1), f i := by
    refine (row 0).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hc)
    split
    · exact hf i
    · exact le_rfl
  rw [ahQRow, sq (max b 0)]
  refine (mul_le_mul_of_nonneg_left all (le_max_right _ _)).trans ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (row i) (mul_nonneg hc (hf i))).trans_eq (by ring)

theorem ahYLo {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) (card : n.divisors.card ≤ 8)
    {a : ℝ} (ha : 0 < a) (au : 2*a < 1) :
    ((n:ℝ)*ahB n a)^2 - 32*((n:ℝ)*ahB n a)*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) ≤
      (d:ℝ)^2 * (1-2*a)^2 * ahQ n (ahL n d a (2*a)) := by
  let b := (n:ℝ)*ahB n a
  let t := 16*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)
  have bp : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (ahBOne hn ha))
  rw [← mul_pow]
  refine le_trans ?_ (ahQLo (ahLNonneg _ _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr au.le)) (ahLLo hn hd card ha au))
  have sub : b^2-2*b*t ≤ (max (b-t) 0)^2 := by
    rcases le_total 0 (b-t) with h | h
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg t]
    · rw [max_eq_right h]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp h, sq_nonneg b]
  refine le_trans (le_of_eq ?_) sub
  unfold b t
  ring

#print axioms ahQNonneg
#print axioms ahXHi
#print axioms ahVHi
#print axioms ahYLo
end Pairing.Work.Growth
