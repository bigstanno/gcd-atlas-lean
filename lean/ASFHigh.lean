import ASFClique
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {p q : ℕ} {a : ℝ} {K : Finset ℕ}

/-- A q-uniform estimate at fixed p, also covering equal primes. -/
theorem asfClique (ks : K ⊆ Icc 1 (2*(p*q)-1)) (hq : q.Prime) (one : 1 ∈ K) (inc : q ∈ K)
    (pg : 3 ≤ p) (le : p ≤ q) (size : 10^7 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    let n := 2*(p*q)
    asfFactor p*(n:ℝ)^(1-3*a) ≤ ∑ k ∈ acPairs (n-1), akWeight K a k * aeV a k := by
  intro n
  have t : (10:ℝ)^7 ≤ n := by exact_mod_cast size
  have sq : (↑(2*p:ℕ):ℝ)^2 ≤ 2*(n:ℝ) := by
    have g : (2*p)^2 ≤ 2*n := by
      unfold n
      nlinarith [Nat.mul_le_mul_left p le]
    exact_mod_cast g
  refine le_trans ?_ (alhClique ks hq one inc pg le (by linarith))
  rw [alhScale]
  have h : 6 ≤ 2*p := by omega
  refine (asfCliqueUpper (p:=p) rfl t
    (by exact_mod_cast h : (6:ℝ) ≤ (↑(2*p:ℕ):ℝ)) sq lo hi).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (alhQ h) (by positivity)) (by positivity)

/-- Convert the observed lower bound to the n^(4a) normalization. -/
theorem asfObserved (ks : K ⊆ Icc 1 (2*(p*q)-1)) (hq : q.Prime)
    (one : 1 ∈ K) (inc : q ∈ K) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    let n := 2*(p*q)
    asfFactor p*(n:ℝ)*(n:ℝ)^a ≤ ((n:ℝ)^a)^4 *
      ∑ k ∈ acPairs (n-1), akWeight K a k * aeV a k := by
  intro n
  have np : (0:ℝ) < n := by unfold n; positivity
  have b := asfClique ks hq one inc pg le size lo hi
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b (show 0 ≤ ((n:ℝ)^a)^4 by positivity))
  rw [mul_left_comm _ (asfFactor p),← Real.rpow_mul_natCast np.le,← Real.rpow_add np,
    show a*(↑(4:ℕ):ℝ)+(1-3*a)=1+a by push_cast; ring, Real.rpow_add np,Real.rpow_one,mul_assoc]

open Board

/-- The entire upper strip down to ten million labels. -/
theorem asfHigh (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) (lo : 2/5 ≤ a) (hi : a ≤ 1/2) :
    1 < nScore a (2*(p*q)) := by
  have hn : 4 ≤ 2*(p*q) := by omega
  have ql := Nat.le_mul_of_pos_left q hp.pos
  have one : 1 ∈ Icc 1 (2*(p*q)-1) := mem_Icc.mpr (by omega)
  have inc : q ∈ Icc 1 (2*(p*q)-1) := mem_Icc.mpr (by omega)
  exact arScoreOfNull hn (by linarith) ((asfHighNull hp hq pg le size lo hi).trans_le
    (asfObserved Subset.rfl hq one inc pg le size lo hi))

#print axioms asfClique
#print axioms asfObserved
#print axioms asfHigh
end Pairing.Work.Growth
