import AULimit
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

/-- A joint estimate, uniform over arbitrarily large exponents once both
coordinates clear their thresholds. -/
theorem auJoint (hp : p.Prime) (pg : 3 ≤ p) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ℕ, ∃ B : ℝ, ∀ q : ℕ, q.Prime → Q ≤ q → ∀ a : ℝ, B ≤ a →
      |Real.log (auRatio p q a) / Real.log p| < ε := by
  have h := ((auRatioLimit hp pg).log (by norm_num)).div_const (Real.log p)
  rw [Real.log_one,zero_div] at h
  have b := Metric.tendsto_nhds.mp h ε he
  rw [auPath,eventually_inf_principal,eventually_atTop] at b
  obtain ⟨⟨Q,B⟩,r⟩ := b
  exact ⟨Q,B,fun q hq l a ha => by
    simpa only [Real.dist_eq,sub_zero] using r (q,a) ⟨l,ha⟩ hq⟩

theorem auCenter (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (lt : p < q)
    (ha : 2 ≤ a) (tie : nScore a (2*(p*q)) = 1) :
    a - Real.log (8*(p:ℝ)*q) / Real.log p =
      Real.log (auRatio p q a) / Real.log p := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have l := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
  rw [auBalance hp hq pg lt ha tie,Real.log_div (by positivity) (by positivity),
    Real.log_rpow pp]
  field_simp

/-- Fixed-p logarithmic crossing law, with the additive constant.
The cutoff may depend on p and epsilon. The measured tie is the only
positive solution of the actual score equation. -/
theorem auLaw (hp : p.Prime) (pg : 3 ≤ p) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∃ v : ℝ, 0 < v ∧ nScore v (2*(p*q)) = 1 ∧
        (∀ t : ℝ, 0 < t → nScore t (2*(p*q)) = 1 → t = v) ∧
        |v - Real.log (8*(p:ℝ)*q) / Real.log p| < ε := by
  obtain ⟨Q,B,h⟩ := auJoint hp pg he
  obtain ⟨R,hR⟩ := atEscape hp pg (max B 2)
  refine ⟨max (p+1) (max Q R),fun q hq hq' => ?_⟩
  obtain ⟨v,hv,_,tie,before,after⟩ := hR q hq (by omega)
  have v2 := (le_max_right B 2).trans hv.le
  refine ⟨v,by linarith,tie,?_,?_⟩
  · intro t ht e
    rcases lt_trichotomy t v with b|b|b
    · exact False.elim ((before t ht b).ne e.symm)
    · exact b
    · exact False.elim ((after t b).ne e)
  · rw [auCenter hp hq pg (by omega) v2 tie]
    exact h q hq (by omega) v ((le_max_left B 2).trans hv.le)

/-- In particular, q can be taken beyond any requested size in the
five-label family. -/
theorem auSix {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ ∃ v : ℝ, 0 < v ∧ nScore v (6*q) = 1 ∧
      |v - Real.log (24*(q:ℝ)) / Real.log 3| < ε := by
  obtain ⟨Q,h⟩ := auLaw (by decide : Nat.Prime 3) (by decide) he
  obtain ⟨q,ge,hq⟩ := Nat.exists_infinite_primes (max (N+1) Q)
  obtain ⟨v,vp,tie,_,e⟩ := h q hq (by omega)
  refine ⟨q,hq,by omega,v,vp,?_,?_⟩
  · rwa [show 6*q=2*(3*q) by ring]
  · norm_num at e
    exact e

#print axioms auJoint
#print axioms auCenter
#print axioms auLaw
#print axioms auSix

end Pairing.Work.Growth
