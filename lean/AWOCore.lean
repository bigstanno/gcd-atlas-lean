import ATTerms
import AWOSmall
import AWORows
import AWOLarge

noncomputable section
namespace Pairing.Work.Growth
variable {p q : ℕ} {a : ℝ}

/-- For p ≥ 5 the contribution of the 2p-copy alone reaches the required
coefficient throughout the middle interval. No primality of q is used. -/
theorem awoCore (hp : p.Prime) (pg : 5 ≤ p) (le : p ≤ q)
    (sz : 500000 ≤ 2*(p*q)) (qbig : 1582 ≤ q) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    atnFactor p*(↑(2*(p*q):ℕ):ℝ)^(1-3*a) ≤ atObs (2*p) a := by
  let n := 2*(p*q)
  have big : (500000:ℝ) ≤ n := by exact_mod_cast sz
  refine le_trans ?_ (attObs (by omega : 0 < 2*p) lo)
  rcases lt_or_ge p 11 with sm|lg
  · exact awoSmall hp pg sm big lo hi
  have sq : (↑(2*p:ℕ):ℝ)^2 ≤ 2*(n:ℝ) := by
    have g : (2*p)^2 ≤ 2*n := by
      unfold n
      nlinarith [Nat.mul_le_mul_left p le]
    exact_mod_cast g
  have far : 1582*(↑(2*p:ℕ):ℝ) ≤ n := by
    have g : 1582*(2*p) ≤ n := by
      unfold n
      nlinarith only [Nat.mul_le_mul_left p qbig]
    exact_mod_cast g
  exact (awoLarge lg big far sq lo hi).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (awoRows hp lg) (sq_nonneg _)) (by positivity))

#print axioms awoCore
end Pairing.Work.Growth
