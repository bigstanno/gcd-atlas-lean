import AKMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {a b x y u v : ℝ} {k j : ℕ}

/-- Nonnegative values with an increasing quotient after division by the kth power. -/
def alRise (a b : ℝ) (k : ℕ) (x y : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ b^k*x ≤ a^k*y

theorem alRise.mul (h : alRise a b k x y) (g : alRise a b j u v)
    (ap : 0 < a) (bp : 0 < b) : alRise a b (k+j) (x*u) (y*v) := by
  refine ⟨mul_nonneg h.1 g.1,mul_nonneg h.2.1 g.2.1,?_⟩
  rw [pow_add,pow_add,mul_mul_mul_comm,mul_mul_mul_comm (a^k)]
  exact mul_le_mul h.2.2 g.2.2 (mul_nonneg (by positivity) g.1) (mul_nonneg (by positivity) h.2.1)

theorem alRise.sum {ι : Type} (s : Finset ι) {f g : ι → ℝ}
    (h : ∀ i ∈ s, alRise a b k (f i) (g i)) :
    alRise a b k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).1, sum_nonneg fun i hi => (h i hi).2.1,?_⟩
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i hi => (h i hi).2.2

theorem alSecant (ap : 0 < a) (ab : a ≤ b) (xp : 1 ≤ x) :
    alRise a b 1 (x^a-1) (x^b-1) := by
  have bp := ap.trans_le ab
  have px : 0 < x := by linarith
  refine ⟨sub_nonneg.mpr (Real.one_le_rpow xp ap.le),sub_nonneg.mpr (Real.one_le_rpow xp bp.le),?_⟩
  have h := convexOn_exp.2 (Set.mem_univ (Real.log x*b)) (Set.mem_univ (0:ℝ))
    (by positivity : 0 ≤ a/b) (sub_nonneg.mpr ((div_le_one bp).mpr ab)) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    show a/b*(Real.log x*b)=Real.log x*a by field_simp,Real.exp_zero,
    ← Real.rpow_def_of_pos px,← Real.rpow_def_of_pos px] at h
  field_simp at h
  rw [pow_one,pow_one]
  linarith only [h]

theorem alBase (ab : a ≤ b) (xp : 1 ≤ x) : alRise a b 0 (x^a) (x^b) := by
  have p : 0 < x := by linarith
  exact ⟨by positivity,by positivity,by simpa using Real.rpow_le_rpow_of_exponent_le xp ab⟩

#print axioms alSecant
end Pairing.Work.Growth
