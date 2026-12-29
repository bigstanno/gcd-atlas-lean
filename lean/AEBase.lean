import ADLater
noncomputable section
namespace Pairing.Work.Growth
open Finset
variable {ι : Type}
def aeAvg (s : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ s, f i) / s.card
def aeCov (s : Finset ι) (f g : ι → ℝ) : ℝ :=
  aeAvg s (fun i => f i * g i) - aeAvg s f * aeAvg s g

theorem aeAdd (s : Finset ι) (f g : ι → ℝ) :
    aeAvg s (fun i => f i + g i) = aeAvg s f + aeAvg s g := by
  rw [aeAvg,aeAvg,aeAvg,sum_add_distrib,add_div]

theorem aeScale (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    aeAvg s (fun i => c * f i) = c * aeAvg s f := by
  rw [aeAvg,aeAvg,← mul_sum,mul_div_assoc]

theorem aeConst {s : Finset ι} (h : s.Nonempty) (c : ℝ) :
    aeAvg s (fun _ => c) = c := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr h
  rw [aeAvg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem aeMono {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i ≤ g i) :
    aeAvg s f ≤ aeAvg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)
end Pairing.Work.Growth
