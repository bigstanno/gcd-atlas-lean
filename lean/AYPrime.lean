import AYScalar
import AUOEdge
noncomputable section
namespace Pairing.Work.Growth.PrimeLarge
open Board Finset
set_option maxHeartbeats 2500000
variable {m : ℕ} {a : ℝ}

/-- Old link rescaled by its largest possible weight. -/
def U (a : ℝ) (k : Fin m × Fin m) := (2 * aeW 1 k)^a
/-- Product of the two incoming weights, normalized at the pair {1,2}. -/
def V (a : ℝ) (k : Fin m × Fin m) :=
  (2 * (recip k.1 * recip k.2))^a

theorem posU (k : Fin m × Fin m) (a : ℝ) : 0 < U a k :=
  Real.rpow_pos_of_pos (mul_pos (by norm_num) (Study03.kn _ _)) _
theorem posV (k : Fin m × Fin m) (a : ℝ) : 0 < V a k := by
  unfold V recip
  positivity

theorem leU {k : Fin m × Fin m} (hk : k ∈ acPairs m) : 2 * aeW 1 k ≤ 1 := by
  by_cases db : k.2.val+1 = 2*(k.1.val+1) ∨ k.1.val+1 = 2*(k.2.val+1)
  · rw [aeW,auoHeavy _ _ db]; norm_num
  have ne : k.1.val ≠ k.2.val := fun h => (mem_filter.mp hk).2 (Fin.ext h)
  unfold aeW
  linarith [auoLight k.1 k.2 ne db]

theorem leV {k : Fin m × Fin m} (hk : k ∈ acPairs m) :
    2 * (recip k.1 * recip k.2) ≤ 1 := by
  have ne : k.1.val ≠ k.2.val := fun h => (mem_filter.mp hk).2 (Fin.ext h)
  have h : (1:ℝ) ≤ (k.1.val:ℝ)+k.2.val := by
    exact_mod_cast (show 1 ≤ k.1.val + k.2.val by omega)
  unfold recip
  rw [← mul_inv, mul_inv_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k.1.val) (Nat.cast_nonneg (α:=ℝ) k.2.val)]

private theorem leg (hp : (m+1).Prime) (i : Fin m) :
    Arrival.kernel 1 i m = recip i * ((m:ℝ)+1)⁻¹ := by
  rw [Study03.kernelValue,
    (Nat.coprime_of_lt_prime (by omega : i.val+1 ≠ 0) (by omega) hp).symm.gcd_eq_one]
  simp [Arrival.size,recip,mul_comm]

theorem normIff (hm : 3 ≤ m) (hp : (m+1).Prime) (a : ℝ) :
    1 < nScore a (m+1) ↔ 0 < aeCov (acPairs m) (U a) (V a) := by
  have u : (U a : Fin m × Fin m → ℝ) =
      fun k => (2:ℝ)^a * aeW a k := by
    funext k
    rw [U,aeW,aeW,Real.mul_rpow (by norm_num) (Study03.kn _ _).le,Halves.power a]
  have v : (V a : Fin m × Fin m → ℝ) =
      fun k => (2*((m:ℝ)+1)^2)^a * aeV a k := by
    funext k
    rw [aeV, Halves.power a, Halves.power a, leg hp, leg hp, V,
      ← Real.mul_rpow (by unfold recip; positivity) (by unfold recip; positivity),
      ← Real.mul_rpow (by positivity) (by unfold recip; positivity)]
    congr 1
    field_simp
  rw [aeScoreIff a (by omega),Nat.add_sub_cancel,u,v,aeCovScale]
  exact (mul_pos_iff_of_pos_left (by positivity)).symm

theorem upperU (hm : 0 < m) (ha : 1 ≤ a) :
    ∑ k ∈ acPairs m, U a k ≤ 4 * (m:ℝ) := by
  have h := Study03.mean_upper m
  rw [Study03.edges_eq, ← Study03.bridge, div_le_iff₀ (by positivity), ← aeSum] at h
  calc
    _ ≤ ∑ k ∈ acPairs m, 2 * aeW 1 k := by
      refine sum_le_sum fun k hk => ?_
      exact (Real.rpow_le_rpow_of_exponent_ge
        (mul_pos (by norm_num) (Study03.kn _ _)) (leU hk) ha).trans (Real.rpow_one _).le
    _ ≤ _ := by rw [← mul_sum]; unfold aeW; linarith only [h]

theorem upperV (ha : 1 ≤ a) (m : ℕ) :
    ∑ k ∈ acPairs m, V a k ≤ 2 * X m := by
  calc
    _ ≤ ∑ k ∈ acPairs m, 2 * (recip k.1 * recip k.2) := by
      refine sum_le_sum fun k hk => ?_
      exact (Real.rpow_le_rpow_of_exponent_ge (by unfold recip; positivity)
        (leV hk) ha).trans (Real.rpow_one _).le
    _ = _ := by rw [← mul_sum,X,Study03.cross_eq,← Study03.bridge,← aeSum]

#print axioms normIff
#print axioms upperU
#print axioms upperV
end Pairing.Work.Growth.PrimeLarge
