import AAEarly
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


def aaStep : ℝ := Real.log 2 / 8

theorem aaStepPos : 0 < aaStep := div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem aaLogBox {d : ℕ} (hd : 0 < d) :
    ((d^8).log2 : ℝ) * aaStep ≤ Real.log (d:ℝ) ∧
    Real.log (d:ℝ) ≤ (((d^8).log2 : ℝ)+1) * aaStep := by
  have p : (d:ℝ) > 0 := by exact_mod_cast hd
  have l : (2:ℝ)^(d^8).log2 ≤ (d:ℝ)^8 := by
    exact_mod_cast Nat.log2_self_le (show d^8 ≠ 0 by positivity)
  have h : (d:ℝ)^8 < (2:ℝ)^((d^8).log2+1) := by exact_mod_cast Nat.lt_log2_self
  have lo := Real.log_le_log (by positivity) l
  have hi := Real.log_le_log (by positivity) h.le
  rw [Real.log_pow,Real.log_pow] at lo hi
  push_cast at lo hi
  unfold aaStep
  constructor <;> linarith only [lo,hi]

private theorem aaBoxLine {i j : ℕ} {x : ℝ} (h : i * aaStep - j * aaStep ≤ x) :
    ((i-j:ℕ):ℝ)*aaStep ≤ max x 0 := by
  rcases le_total j i with le|le
  · rw [Nat.cast_sub le,sub_mul]
    exact h.trans (le_max_left _ _)
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,zero_mul]
    exact le_max_right _ _

private theorem aaBoxTop {i j : ℕ} {x : ℝ} (h : x ≤ i * aaStep - j * aaStep) :
    max x 0 ≤ ((i-j:ℕ):ℝ)*aaStep := by
  apply max_le _ (mul_nonneg (Nat.cast_nonneg _) aaStepPos.le)
  rcases le_total j i with le|le
  · rw [Nat.cast_sub le,sub_mul]
    exact h
  · exact h.trans ((sub_nonpos.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr le) aaStepPos.le)).trans
      (mul_nonneg (Nat.cast_nonneg _) aaStepPos.le))

theorem aaBox {i d : ℕ} {x : ℝ} (hd : 0 < d) (lo : i*aaStep ≤ x)
    (hi : x ≤ (i+1:ℝ)*aaStep) :
    (↑((i-1-(d^8).log2)^2 : ℕ):ℝ)*aaStep^2 ≤ (max (x-Real.log (d:ℝ)) 0)^2 ∧
    (max (x-Real.log (d:ℝ)) 0)^2 ≤ (↑((i+1-(d^8).log2)^2 : ℕ):ℝ)*aaStep^2 := by
  obtain ⟨l,h⟩ := aaLogBox hd
  have a : (↑i:ℝ)*aaStep - ↑((d^8).log2+1:ℕ)*aaStep ≤ x-Real.log (d:ℝ) := by
    push_cast; linarith only [lo,h]
  have b : x-Real.log (d:ℝ) ≤ ↑(i+1:ℕ)*aaStep - ↑(d^8).log2*aaStep := by
    push_cast; linarith only [hi,l]
  rw [Nat.cast_pow,Nat.cast_pow,← mul_pow,← mul_pow, Nat.sub_sub, Nat.add_comm 1]
  exact ⟨pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) aaStepPos.le) (aaBoxLine a) 2,
    pow_le_pow_left₀ (le_max_right _ _) (aaBoxTop b) 2⟩

#print axioms aaStepPos
#print axioms aaLogBox
#print axioms aaBox
end Pairing.Work.Growth
