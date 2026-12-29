import AUFThird
import AUHCopy

noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 1200000
variable {q : ℕ} {a : ℝ}

/-- The bound losing 10n pairs works from q=5, when 512 ≥ 450.
At q=4 it only gives 266 against 288, although the exact count is 306. -/
theorem audCount (hq : 5 ≤ q) :
    (↑(6*q:ℕ):ℝ)^2 / 2 ≤ ((acPairs (6*q-1) \ aufPairs q).card:ℝ) := by
  have sub : aufPairs q ⊆ acPairs (6*q-1) := filter_subset _ _
  have eq := congrArg (fun n : ℕ => (n:ℝ)) (card_sdiff_add_card_eq_card sub)
  rw [Nat.cast_add, aeCard, Nat.cast_sub (by omega : 1 ≤ 6*q), Nat.cast_one] at eq
  have cap : ((aufPairs q).card:ℝ) ≤ 10*(↑(6*q:ℕ):ℝ) := by
    exact_mod_cast aufCount (show 0 < q by omega)
  have big : (30:ℝ) ≤ (↑(6*q:ℕ):ℝ) := by exact_mod_cast (show 30 ≤ 6*q by omega)
  nlinarith only [eq,cap,big]

/-- At exponent 1/3 every triangle contributes at least 1/n². -/
theorem audOrdinary (hq : 5 ≤ q) : 1/2 ≤ aufOrdinary q (1/3) := by
  let n := 6*q
  let S := acPairs (n-1) \ aufPairs q
  let x := (n:ℝ)^(-(2*(1/3:ℝ)))
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by unfold n; omega)
  have xp : 0 ≤ x := by unfold x; positivity
  have m : n-1 < n := by unfold n; omega
  have ha : (0:ℝ) ≤ 1/3 := by norm_num
  have w (k : Fin (n-1) × Fin (n-1)) : x ≤ aeW (1/3) k :=
    (aufKernel ha (k.1.isLt.trans m) (k.2.isLt.trans m)).1
  have v (k : Fin (n-1) × Fin (n-1)) : x*x ≤ aeV (1/3) k := by
    have b := (aufKernel ha (k.1.isLt.trans m) m).1
    exact mul_le_mul b (aufKernel ha (k.2.isLt.trans m) m).1 xp (xp.trans b)
  calc
    (1:ℝ)/2 = (n:ℝ)^2 / 2 * (x * (x*x)) := by
      unfold x
      rw [← Real.rpow_two,div_mul_eq_mul_div,← Real.rpow_add p,← Real.rpow_add p,
        ← Real.rpow_add p,show (2:ℝ) + (-(2*(1/3)) + (-(2*(1/3)) + -(2*(1/3)))) = 0 by ring,
        Real.rpow_zero]
    _ ≤ (S.card:ℝ) * (x * (x*x)) :=
      mul_le_mul_of_nonneg_right (audCount hq) (by positivity)
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun k _ => mul_le_mul (w k) (v k) (mul_nonneg xp xp) (xp.trans (w k))

theorem audCopy : 1/2 ≤ atObs 6 (1/3) := by
  have h := (aufBoth (n:=6) le_rfl (show (0:ℝ) ≤ 1/3 by norm_num)).2
  rwa [show (2:ℝ)-6*(1/3)=0 by norm_num,Real.rpow_zero] at h

/-- The exact copy is a subset of the retained part, which also includes mixed pairs. -/
theorem audRetained (hq : 0 < q) (a : ℝ) : atObs 6 a ≤ aufRetained q a := by
  let T := (acPairs (6*q-1)).filter (fun k => q ∣ k.1.val+1 ∧ q ∣ k.2.val+1)
  have eq : atObs 6 a = ∑ k ∈ T, aeW a k * aeV a k := by
    have h := auhCopy (p:=3) (by decide) hq a
    dsimp only at h
    rw [show 2*(3*q)=6*q by ring] at h
    exact h
  have sub : T ⊆ aufPairs q := by
    intro k h
    obtain ⟨hk,hi,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hk,Or.inl hi⟩
  have pos (i j : ℕ) : 0 ≤ Arrival.kernel a i j := by
    rw [Halves.power]
    exact Real.rpow_nonneg (Study03.kn _ _).le _
  rw [eq]
  exact sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => mul_nonneg (pos _ _) (mul_nonneg (pos _ _) (pos _ _)))

#print axioms audCount
#print axioms audOrdinary
#print axioms audCopy
#print axioms audRetained

end Pairing.Work.Growth
