import ATFamily
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {n p q i j : ℕ} {a : ℝ}

private theorem atdPos (a : ℝ) (i j : ℕ) : 0 < Arrival.kernel a i j := by
  rw [Halves.power]
  exact Real.rpow_pos_of_pos (Study03.kn _ _) _

private theorem atdAnti {b : ℝ} (h : b ≤ a) (i j : ℕ) :
    Arrival.kernel a i j ≤ Arrival.kernel b i j := by
  rw [Halves.power a, Halves.power b]
  apply Real.rpow_le_rpow_of_exponent_ge (Study03.kn _ _) _ h
  rw [Study03.kernelValue,div_le_one (mul_pos (Arrival.sizePos i) (Arrival.sizePos j)),
      ← Arrival.castSize,← Arrival.castSize,sq]
  exact_mod_cast Nat.mul_le_mul (Nat.gcd_le_left _ (Nat.succ_pos _))
    (Nat.gcd_le_right _ (Nat.succ_pos _))


theorem atdOld (n : ℕ) : Antitone (atNull n) := by
  intro a b h
  let s := acPairs (n-1)
  have u : (∑ k ∈ s, aeW b k) ≤ (∑ k ∈ s, aeW a k) :=
    sum_le_sum fun k _ => atdAnti h k.1 k.2
  have v : aeAvg s (aeV b) ≤ aeAvg s (aeV a) :=
    aeMono (fun k _ => mul_le_mul (atdAnti h k.1 (n-1)) (atdAnti h k.2 (n-1))
      (atdPos b k.2 (n-1)).le (atdPos a k.1 (n-1)).le)
  exact mul_le_mul u v
    (div_nonneg (sum_nonneg fun k _ => (mul_pos (atdPos b k.1 (n-1)) (atdPos b k.2 (n-1))).le)
      (Nat.cast_nonneg _))
    (sum_nonneg fun k _ => (atdPos a k.1 k.2).le)

theorem atdMass (a : ℝ) (hn : 4 ≤ n) : 0 < atObs n a :=
  sum_pos (fun k _ => mul_pos (atdPos a k.1 k.2)
    (mul_pos (atdPos a k.1 (n-1)) (atdPos a k.2 (n-1)))) (aeNE (by omega : 2 ≤ n-1))

/-- For the unscaled baseline a single half-exponent estimate
controls the entire ray. -/
theorem atdBound (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2*(p*q)) (lo : 1/2 ≤ a) :
    let n := 2*(p*q)
    atNull n a * Real.sqrt n < atnFactor p := by
  intro n
  have hn : 4 ≤ n := by unfold n; omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have t := (atCost hn (by norm_num : (0:ℝ) < 1/2)).trans_lt
    (atnHighNull hp hq pg le size (by norm_num) le_rfl)
  change ((n:ℝ)^(1/2:ℝ))^4*atNull n (1/2) < atnFactor p*(n:ℝ)*(n:ℝ)^(1/2:ℝ) at t
  rw [← Real.sqrt_eq_rpow,show (4:ℕ)=2*2 by decide,pow_mul, Real.sq_sqrt np.le] at t
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (atdOld n lo) (Real.sqrt_nonneg _)) ?_
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (n:ℝ)*Real.sqrt n by positivity)
  rw [show atNull n (1/2) * Real.sqrt n * ((n:ℝ)*Real.sqrt n) =
    (n:ℝ)^2 * atNull n (1/2) by
      rw [show ∀ x y z : ℝ, x*y*(z*y) = y^2*z*x from by intros;ring, Real.sq_sqrt np.le]
      ring, ← mul_assoc]
  exact t

#print axioms atdOld
#print axioms atdMass
#print axioms atdBound
end Pairing.Work.Growth
