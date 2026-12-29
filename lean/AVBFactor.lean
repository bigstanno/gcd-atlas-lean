import AVBMean
import AVBZeta

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

variable {p : ℕ}

private theorem avbSqPos (hp : p.Prime) : 0 < (p:ℝ)^2 - 1 := by
  have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  nlinarith

theorem avbEEq (hp : p.Prime) :
    avbE p = avbG p ^ 2 + (avbP p ^ 2 - avbG p ^ 2) * ((avbP p - 1) / ((p:ℝ)^2 - 1)) := by
  have := hp.pos
  have a : avbP p ^ 2 = (p:ℝ)^(4/3:ℝ) := by
    rw [avbP,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have b : avbP p ^ 3 = (p:ℝ)^2 := by
    rw [avbP,← Real.rpow_mul_natCast (by positivity),
      show (2:ℝ)/3*↑(3:ℕ)=2 by norm_num,Real.rpow_two]
  have u : 0 < avbP p := by unfold avbP; positivity
  have v : 1 < (p:ℝ)^2 := sub_pos.mp (avbSqPos hp)
  have w : 0 < 1 - 1 / (p:ℝ)^2 :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr v)
  rw [avbE,div_eq_iff w.ne',← a,show (p:ℝ)^(2/3:ℝ) = avbP p by rfl,← b]
  have z : 0 < avbP p ^ 3 - 1 := b.symm ▸ avbSqPos hp
  field_simp
  ring

theorem avbFRule (hp : p.Prime) (d : ℕ) :
    (p:ℝ)^2 * avbF (p*d) = (avbP p - 1) * avbF d + (if p ∣ d then avbF d else 0) := by
  rcases eq_or_ne d 0 with rfl|hd
  · simp [avbF]
  have := hp.pos
  unfold avbF
  rw [avbJStep hp (Nat.pos_of_ne_zero hd),Nat.cast_mul,mul_pow]
  split <;> field_simp
  ring

/-- Summing the prime-step relation over the full series identifies the
part carried by the positive powers of p. -/
private theorem avbMultiples (hp : p.Prime) {f : ℕ → ℝ} (hf : Summable f)
    (step : ∀ d, (p:ℝ)^2 * f (p*d) =
      (avbP p - 1) * f d + (if p ∣ d then f d else 0)) :
    (∑' d, if p ∣ d then f d else 0) = ((avbP p - 1) / ((p:ℝ)^2 - 1)) * ∑' d, f d := by
  let H := fun d => if p ∣ d then f d else 0
  have s : Summable H := by
    refine Summable.of_norm_bounded hf.norm (fun d => ?_)
    unfold H
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have inj : Function.Injective (fun d : ℕ => p*d) :=
    fun _ _ h => Nat.mul_left_cancel hp.pos h
  have supp : Function.support H ⊆ Set.range (fun d => p*d) := by
    intro d hd
    have h : p ∣ d := by
      by_contra h
      exact hd (by simp [H,h])
    obtain ⟨l,hl⟩ := h
    exact ⟨l,hl.symm⟩
  have eq : (∑' d, f (p*d)) = ∑' d, H d := by
    rw [← inj.tsum_eq supp]
    exact tsum_congr fun d => (ite_eq_left (Nat.dvd_mul_right p d)).symm
  have e : (∑' d, (p:ℝ)^2 * f (p*d)) = ∑' d, ((avbP p-1)*f d + H d) :=
    tsum_congr step
  rw [tsum_mul_left,eq,(hf.mul_left _).tsum_add s,tsum_mul_left] at e
  change (∑' d, H d) = _
  rw [div_mul_eq_mul_div, eq_div_iff (avbSqPos hp).ne']
  linarith only [e]

/-- An exact local Euler factor, valid also in the presence of a weight
at a different prime that is unchanged by multiplication by p. -/
theorem avbFactor (hp : p.Prime) {f : ℕ → ℝ} (hf : Summable f)
    (step : ∀ d, (p:ℝ)^2 * f (p*d) =
      (avbP p - 1) * f d + (if p ∣ d then f d else 0)) :
    HasSum (fun d => f d * avbB p d ^ 2) (avbE p * ∑' d, f d) := by
  let H := fun d => if p ∣ d then f d else 0
  have s : Summable H := by
    refine Summable.of_norm_bounded hf.norm (fun d => ?_)
    unfold H
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have eq : (fun d => f d * avbB p d ^ 2) =
      fun d => avbG p ^ 2 * f d + (avbP p ^ 2 - avbG p ^ 2) * H d := by
    funext d
    unfold H avbB
    split <;> ring
  have h := (hf.hasSum.mul_left (avbG p ^ 2)).add (s.hasSum.mul_left
    (avbP p ^ 2 - avbG p ^ 2))
  have t : (∑' d, H d) = _ := avbMultiples hp hf step
  rw [t] at h
  rw [eq,avbEEq hp,add_mul,mul_assoc]
  exact h

#print axioms avbEEq
#print axioms avbFRule
#print axioms avbFactor
end Pairing.Work.Growth
