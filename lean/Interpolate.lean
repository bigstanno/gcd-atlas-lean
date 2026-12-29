import LimitShift
open Filter
open scoped Topology
noncomputable section
namespace Pairing
set_option maxHeartbeats 2000000
variable {L R X Y T u : ℝ}

def mix (L R X Y : ℝ) := ((R-1)*X + (1-L)*Y)/(R-L)
lemma self (h : L<R) : mix L R L R = 1 := by
  rw [mix,div_eq_iff (sub_pos.mpr h).ne'];ring

theorem cancel (h : L<R) (X Y u : ℝ) :
    (mix L R X Y-1)/u = mix L R ((X-L)/u) ((Y-R)/u) := by
  conv_lhs => rw [← self h]
  unfold mix
  simp only [div_eq_mul_inv]; ring

lemma sandwich (h : L<R) (l : L≤1) (r : 1≤R) {c d : ℝ}
    (x : c≤X ∧ X≤d) (y : c≤Y ∧ Y≤d) : c≤mix L R X Y ∧ mix L R X Y≤d := by
  rw [mix,le_div_iff₀ (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)]
  have a := sub_nonneg.mpr l
  have b := sub_nonneg.mpr r
  constructor
  · linarith [mul_le_mul_of_nonneg_left x.1 b,mul_le_mul_of_nonneg_left y.1 a]
  linarith [mul_le_mul_of_nonneg_left x.2 b,mul_le_mul_of_nonneg_left y.2 a]

theorem stable (h : L<R) (l : L≤1) (r : 1≤R) {x y d : ℝ}
    (a : |X-x|≤d) (b : |Y-y|≤d) : |mix L R X Y-mix L R x y|≤d := by
  rw [show mix L R X Y-mix L R x y = mix L R (X-x) (Y-y) by
    unfold mix; simp only [div_eq_mul_inv]; ring]
  exact abs_le.mpr (sandwich h l r (abs_le.mp a) (abs_le.mp b))

theorem pairedLimit {ι : Type*} {f : Filter ι} {l r x y w : ι → ℝ} {c : ℝ}
    (sep : ∀ᶠ i in f, l i < r i ∧ l i ≤ 1 ∧ 1 ≤ r i)
    (hx : Tendsto (fun i => (x i-l i)/w i) f (𝓝 c))
    (hy : Tendsto (fun i => (y i-r i)/w i) f (𝓝 c)) :
    Tendsto (fun i => (mix (l i) (r i) (x i) (y i)-1)/w i) f (𝓝 c) := by
  have lower := hx.min hy
  have upper := hx.max hy
  rw [min_self] at lower
  rw [max_self] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [sep] with i h
    rw [cancel h.1]
    exact (sandwich h.1 h.2.1 h.2.2 ⟨min_le_left _ _,le_max_left _ _⟩
      ⟨min_le_right _ _,le_max_right _ _⟩).1
  filter_upwards [sep] with i h
  rw [cancel h.1]
  exact (sandwich h.1 h.2.1 h.2.2 ⟨min_le_left _ _,le_max_left _ _⟩
    ⟨min_le_right _ _,le_max_right _ _⟩).2
#print axioms pairedLimit
end Pairing
