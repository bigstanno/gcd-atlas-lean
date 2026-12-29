import ABDigit
noncomputable section
namespace Pairing.Work.Growth
open Finset

set_option maxHeartbeats 1000000

/-- Integer enclosure of m times the log denominator, using a row oracle. -/
def acFlo (r : ℕ → ℕ → Bool → ℕ) (m : ℕ) (up : Bool) (i : ℕ) : ℕ :=
  m * (acD (i+1) + acD (m+1) + (if up then 2 else 0)) - 2 * r m (i+1) (!up)

/-- Integer enclosure of the incoming log denominator. -/
def acTlo (m : ℕ) (up : Bool) (i : ℕ) : ℕ :=
  (acD (i+1) + acD (m+1) + (if up then 2 else 0)) -
    2 * (acD (Nat.gcd (i+1) (m+1)) + (if up then 0 else 1))

private theorem acTruncLo {a b : ℕ} {x : ℝ} (hn : 0 ≤ x)
    (he : ((a:ℝ) - b)*acStep ≤ x) :
    ((a - b : ℕ):ℝ)*acStep ≤ x := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
    exact he
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_mul]
    exact hn

private theorem acTruncHi {a b : ℕ} {x : ℝ}
    (he : x ≤ ((a:ℝ) - b)*acStep) :
    x ≤ ((a - b : ℕ):ℝ)*acStep := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
    exact he
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_mul]
    exact he.trans (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge h))) acStepPos.le)

private theorem acGLeLog (i j : ℕ) : abG i j ≤ abLog i := by
  have hg := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  have hl := Nat.le_of_dvd (Nat.succ_pos i) (Nat.gcd_dvd_left (i+1) (j+1))
  unfold abG abLog
  exact Real.log_le_log (by exact_mod_cast hg) (by exact_mod_cast hl)

private theorem acLogMono {m i : ℕ} (hi : i < m) : abLog i ≤ abLog m := by
  unfold abLog
  exact Real.log_le_log (by positivity)
    (by exact_mod_cast (show i+1 ≤ m+1 by omega))

theorem acFloBox (r : ℕ → ℕ → Bool → ℕ) (m i : ℕ) (hi : i < m)
    (h : (r m (i+1) false:ℝ)*acStep ≤ abGRow m i ∧
      abGRow m i ≤ (r m (i+1) true:ℝ)*acStep) :
    (acFlo r m false i:ℝ)*acStep ≤ acF m i ∧
      acF m i ≤ (acFlo r m true i:ℝ)*acStep := by
  have hg : abGRow m i ≤ (m:ℝ)*abLog i := by
    calc
      abGRow m i ≤ ∑ _j ∈ range m, abLog i := sum_le_sum fun j _ => acGLeLog i j
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hn : 0 ≤ acF m i := by
    unfold acF
    linarith only [hg, mul_le_mul_of_nonneg_left (acLogMono hi) (Nat.cast_nonneg (α:=ℝ) m)]
  have hi' := acDBox (Nat.succ_pos i)
  have hm' := acDBox (Nat.succ_pos m)
  have hm0 := Nat.cast_nonneg (α:=ℝ) m
  unfold acFlo
  constructor
  · apply acTruncLo hn
    simp only [acF, Bool.not_false, Bool.false_eq_true, ite_false, add_zero,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    unfold abLog
    linarith only [mul_le_mul_of_nonneg_left hi'.1 hm0, mul_le_mul_of_nonneg_left hm'.1 hm0, h.2]
  · apply acTruncHi
    simp only [acF, Bool.not_true, ite_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    unfold abLog
    linarith only [mul_le_mul_of_nonneg_left hi'.2 hm0, mul_le_mul_of_nonneg_left hm'.2 hm0, h.1]

theorem acTloBox (m i : ℕ) (hi : i < m) :
    (acTlo m false i:ℝ)*acStep ≤ acT m i ∧
      acT m i ≤ (acTlo m true i:ℝ)*acStep := by
  have hn : 0 ≤ acT m i := by
    unfold acT abIn
    linarith only [acGLeLog i m, acLogMono hi]
  have hi' := acDBox (Nat.succ_pos i)
  have hm' := acDBox (Nat.succ_pos m)
  have hg := acDBox (Nat.gcd_pos_of_pos_left (m+1) (Nat.succ_pos i))
  unfold acTlo
  constructor
  · apply acTruncLo hn
    simp only [acT, Bool.false_eq_true, ite_false, add_zero,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    unfold abLog abIn abG
    linarith only [hi'.1, hm'.1, hg.2]
  · apply acTruncHi
    simp only [acT, ite_true, add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    unfold abLog abIn abG
    linarith only [hi'.2, hm'.2, hg.1]

#print axioms acFloBox
#print axioms acTloBox

end Pairing.Work.Growth
