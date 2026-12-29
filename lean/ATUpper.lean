import ATTerms
import ATCLarge
import ATRRows
import ATSSmall
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {n p q i j : ℕ} {a : ℝ}

theorem atCore (hp : p.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    let n := 2*(p*q)
    atnFactor p*(n:ℝ)^(1-3*a) ≤ atObs (2*p) a := by
  intro n
  have big : (5000000:ℝ) ≤ n := by exact_mod_cast size
  refine le_trans ?_ (attObs (by omega : 0 < 2*p) lo)
  rcases lt_or_ge p 11 with sm|lg
  · exact atsSmall hp pg sm big lo hi
  have sq : (↑(2*p:ℕ):ℝ)^2 ≤ 2*(n:ℝ) := by
    have g : (2*p)^2 ≤ 2*n := by
      unfold n
      nlinarith [Nat.mul_le_mul_left p le]
    exact_mod_cast g
  exact (atcLarge lg big sq lo hi).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (atrRows lg) (sq_nonneg _)) (by positivity))

def atNull (n : ℕ) (a : ℝ) :=
  (∑ k ∈ acPairs (n-1), aeW a k) * aeAvg (acPairs (n-1)) (aeV a)

theorem atCost (hn : 4 ≤ n) (ha : 0 < a) :
    ((n:ℝ)^a)^4 * atNull n a ≤ aoNull n a := by
  have c := mul_le_mul_of_nonneg_left
    (aoOldBound hn ha (K:=Icc 1 (n-1)) Subset.rfl) (ahVPos hn a)
  rw [ahVscale hn] at c
  have w (k : Fin (n-1) × Fin (n-1)) : aeW a k = akWeight (Icc 1 (n-1)) a k := afEdge ha k
  simp only [atNull,w]
  rw [aoNull,ahVscale hn,mul_comm (∑ k ∈ acPairs (n-1), akWeight (Icc 1 (n-1)) a k),← mul_assoc]
  exact c

theorem atOfCore (hp : 0 < p) (hq : 0 < q) (hn : 4 ≤ 2*(p*q))
    (win : atNull (2*(p*q)) a < atObs (2*p) a) : 1 < nScore a (2*(p*q)) := by
  rw [aeScoreIff _ hn]
  have h := win.trans_le (atCopy hq hp a)
  have sp : 0 < ((acPairs (2*(p*q)-1)).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (aeNE (show 2 ≤ 2*(p*q)-1 by omega))
  simp only [aeCov,sub_pos,aeAvg]
  rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right sp]
  exact h

/-- The triangles on q-multiples alone beat the entire independent baseline. -/
theorem atWins (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    atNull (2*(p*q)) a < atObs (2*p) a := by
  let n := 2*(p*q)
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by unfold n; omega)
  have b := atCore hp pg le size lo hi
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((n:ℝ)^a)^4 by positivity)
  refine lt_of_le_of_lt (atCost (by omega : 4 ≤ 2*(p*q)) (by linarith : 0 < a)) ?_
  refine (atnHighNull hp hq pg le size lo hi).trans_le ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b (show 0 ≤ ((n:ℝ)^a)^4 by positivity))
  change atnFactor p*(n:ℝ)*(n:ℝ)^a = ((n:ℝ)^a)^4 * (atnFactor p*(n:ℝ)^(1-3*a))
  rw [mul_left_comm _ (atnFactor p),← Real.rpow_mul_natCast np.le,← Real.rpow_add np,
    show a*(↑(4:ℕ):ℝ)+(1-3*a)=1+a by push_cast; ring, Real.rpow_add np,Real.rpow_one,mul_assoc]

#print axioms atCore
#print axioms atCost
#print axioms atOfCore
#print axioms atWins
end Pairing.Work.Growth
