import ATDecay
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {n p q i j : ℕ} {a : ℝ}

/-- Any prescribed exponent at least one half is eventually beaten
even by the copy alone. The baseline still uses the full graph. -/
theorem atFixedExponent (hp : p.Prime) (pg : 3 ≤ p) (lo : 1/2 ≤ a) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      5000000 ≤ 2*(p*q) ∧ p ≤ q ∧ atNull (2*(p*q)) a < atObs (2*p) a := by
  have w := atdMass a (show 4 ≤ 2*p by omega)
  obtain ⟨k,hk⟩ := exists_nat_gt ((atnFactor p / atObs (2*p) a)^2)
  refine ⟨max 5000000 (max p k),fun q hq h => ?_⟩
  have nq := Nat.le_mul_of_pos_left q hp.pos
  have size : 5000000 ≤ 2*(p*q) := by omega
  have le : p ≤ q := by omega
  refine ⟨size,le,?_⟩
  have d : (atnFactor p / atObs (2*p) a)^2 < (↑(2*(p*q):ℕ):ℝ) :=
    hk.trans_le (by exact_mod_cast (show k ≤ 2*(p*q) by omega))
  have r := Real.lt_sqrt_of_sq_lt d
  have large := (div_lt_iff₀ w).mp r
  rw [mul_comm] at large
  exact lt_of_mul_lt_mul_right ((atdBound hp hq pg le size lo).trans large)
    (Real.sqrt_nonneg _)

/-- For fixed p the true positive crossing escapes every fixed bound
as q tends to infinity through the primes. -/
theorem atEscape (hp : p.Prime) (pg : 3 ≤ p) (B : ℝ) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∃ v : ℝ, B < v ∧ 3/2 < v ∧ nScore v (2*(p*q)) = 1 ∧
        (∀ t : ℝ, 0 < t → t < v → 1 < nScore t (2*(p*q))) ∧
        (∀ t : ℝ, v < t → nScore t (2*(p*q)) < 1) := by
  obtain ⟨Q,h⟩ := atFixedExponent hp pg (le_max_right B (1/2:ℝ))
  refine ⟨Q,fun q hq hQ => ?_⟩
  obtain ⟨sz,le,win⟩ := h q hq hQ
  have g := atOfCore hp.pos hq.pos (by omega) win
  obtain ⟨v,r,tie,pre,post,_⟩ := atShape hp hq pg le sz
  refine ⟨v,?_,r,tie,pre,post⟩
  refine lt_of_le_of_lt (le_max_left B (1/2:ℝ)) ?_
  rcases lt_trichotomy (max B (1/2:ℝ)) v with t | e | t
  · exact t
  · rw [e,tie] at g
    exact False.elim (lt_irrefl _ g)
  · exact False.elim ((post _ t).not_ge g.le)

/-- A nonvacuous specialization using arbitrarily large primes. -/
theorem atFiveEscape (B : ℝ) (q₀ : ℕ) :
    ∃ q : ℕ, q₀ < q ∧ q.Prime ∧ 5000000 ≤ 2*(3*q) ∧
      ∃ v : ℝ, B < v ∧ nScore v (2*(3*q)) = 1 ∧ atGap q v < 0 := by
  obtain ⟨Q,h⟩ := atEscape (by decide : Nat.Prime 3) (by decide) B
  obtain ⟨q,r,hq⟩ := Nat.exists_infinite_primes (max 5000000 (max Q (q₀+1)))
  obtain ⟨v,b,_,tie,_⟩ := h q hq (by omega)
  exact ⟨q,by omega,hq,by omega,v,b,tie,atGapAtTie (by omega) tie⟩

#print axioms atFixedExponent
#print axioms atEscape
#print axioms atFiveEscape
end Pairing.Work.Growth
