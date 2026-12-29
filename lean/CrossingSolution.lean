import CrossingDefs
import ATMain
import ATEscape
import ATLink
import AULaw
import AUConstant
import AUPhase
import AUCMain
import AVMain
import AVSSharp
import AVBExact
import AVBURate
import AWMain
import PIdentity

noncomputable section

namespace PrimeAtlas.Spec

open Finset Pairing.Board Pairing.Work.Growth

private theorem rawKernel_eq (a : ℝ) (i j : ℕ) :
    rawKernel a i j = Arrival.kernel a i j := by
  unfold rawKernel
  rw [Halves.power, Study03.kernelValue, Arrival.size, Arrival.size]
  push_cast
  rfl

private theorem rawOffSum_eq {m : ℕ} (f : Fin m → Fin m → ℝ) :
    rawOffSum f = Study03.total f := by
  unfold rawOffSum Study03.total Study03.off
  rfl

/-- Exact definitional bridge: `rawObs` agrees identically with Prime Atlas's `atObs`
for all `n : ℕ` and all real `a`. -/
theorem rawObs_eq_atObs (a : ℝ) (n : ℕ) :
    rawObs a n = atObs n a := by
  unfold rawObs atObs
  rw [rawOffSum_eq, ← aeSum]
  refine sum_congr rfl fun k _ => ?_
  simp only [rawKernel_eq]
  rfl

/-- Exact definitional bridge: `rawScore` (defined purely from `Nat.gcd` and `Finset.sum`)
agrees identically with Prime Atlas's `nScore` for all `n ≥ 4` and all real `a`. -/
theorem rawScore_eq_nScore (a : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    rawScore a n = nScore a n := by
  rw [pIdentity a hn]
  unfold rawScore
  simp only [rawOffSum_eq, rawKernel_eq]

private theorem rawSharpB_eq (p : ℕ) (ε : ℝ) : rawSharpB p ε = avsSharpB p ε := rfl

private theorem rawSharpQ_eq (p : ℕ) (ε : ℝ) : rawSharpQ p ε = avsSharpQ p ε := rfl

private theorem rawEulerE_eq (ℓ : ℕ) : rawEulerE ℓ = avbE ℓ := rfl

private theorem rawLimitL3_eq : rawLimitL3 = avbClosed := rfl

private theorem two_pq_ge_four {p q : ℕ} (pg : 3 ≤ p) (le : p ≤ q) :
    4 ≤ 2 * (p * q) := by
  have := Nat.mul_le_mul pg (pg.trans le)
  omega

private theorem two_pq_ge_four_prime {p q : ℕ} (pg : 3 ≤ p) (hq : q.Prime) :
    4 ≤ 2 * (p * q) := by
  have := Nat.mul_le_mul pg hq.two_le
  omega

-- === AT / AS ===

theorem spec_atShape {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2 * (p * q)) :
    let n := 2 * (p * q)
    ∃ v : ℝ, 3 / 2 < v ∧ rawScore v n = 1 ∧
      (∀ a : ℝ, 0 < a → a < v → 1 < rawScore a n) ∧
      (∀ a : ℝ, v < a → rawScore a n < 1) ∧
      StrictAntiOn (fun a => rawScore a n) (Set.Ici v) := by
  have hn := two_pq_ge_four pg le
  have hEq : (fun a => rawScore a (2 * (p * q))) = (fun a => nScore a (2 * (p * q))) := by
    funext a
    exact rawScore_eq_nScore a hn
  simpa only [hEq, rawScore_eq_nScore _ hn] using atShape hp hq pg le size

theorem spec_atUnique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 5000000 ≤ 2 * (p * q)) :
    ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1 := by
  have hn := two_pq_ge_four pg le
  simpa only [rawScore_eq_nScore _ hn] using atUnique hp hq pg le size

theorem spec_atEscape {p : ℕ} (hp : p.Prime) (pg : 3 ≤ p) (B : ℝ) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∃ v : ℝ, B < v ∧ 3 / 2 < v ∧ rawScore v (2 * (p * q)) = 1 ∧
        (∀ t : ℝ, 0 < t → t < v → 1 < rawScore t (2 * (p * q))) ∧
        (∀ t : ℝ, v < t → rawScore t (2 * (p * q)) < 1) := by
  obtain ⟨Q, hQ⟩ := atEscape hp pg B
  refine ⟨max Q p, fun q hq hle => ?_⟩
  have hn := two_pq_ge_four pg (le_trans (le_max_right Q p) hle)
  simpa only [rawScore_eq_nScore _ hn] using hQ q hq (le_trans (le_max_left Q p) hle)

theorem spec_asWide {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {a : ℝ} (ha : 0 < a) (ua : a ≤ 1 / 1024) :
    1 < rawScore a (2 * (p * q)) := by
  have hn := two_pq_ge_four pg le
  rw [rawScore_eq_nScore a hn]
  exact asWide hp hq pg le ha ua

theorem spec_asLarge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 256 ≤ q) {a : ℝ} (ha : 0 < a) (ua : a ≤ 1 / 512) :
    1 < rawScore a (2 * (p * q)) := by
  have hn := two_pq_ge_four pg le
  rw [rawScore_eq_nScore a hn]
  exact asLarge hp hq pg le big ha ua

-- === AU / AV: Exact Logarithmic Crossing Law, Constant 8, and Sharp 2-Term Expansion ===

theorem spec_auLaw {p : ℕ} (hp : p.Prime) (pg : 3 ≤ p) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∃ v : ℝ, 0 < v ∧ rawScore v (2 * (p * q)) = 1 ∧
        (∀ t : ℝ, 0 < t → rawScore t (2 * (p * q)) = 1 → t = v) ∧
        |v - Real.log (8 * (p : ℝ) * q) / Real.log p| < ε := by
  obtain ⟨Q, hQ⟩ := auLaw hp pg he
  refine ⟨Q, fun q hq hle => ?_⟩
  have hn := two_pq_ge_four_prime pg hq
  simpa only [rawScore_eq_nScore _ hn] using hQ q hq hle

theorem spec_auIdentify {p : ℕ} (hp : p.Prime) (pg : 3 ≤ p) {c : ℝ} (hc : 0 < c)
    (fit : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ q : ℕ, q.Prime ∧ N ≤ q ∧
      ∃ t : ℝ, 0 < t ∧ rawScore t (2 * (p * q)) = 1 ∧
        |t - Real.log (c * p * q) / Real.log p| < ε) : c = 8 := by
  refine auIdentify hp pg hc (fun ε he N => ?_)
  obtain ⟨q, hq, hle, t, ht, tie, close⟩ := fit ε he N
  have hn := two_pq_ge_four_prime pg hq
  rw [rawScore_eq_nScore t hn] at tie
  exact ⟨q, hq, hle, t, ht, tie, close⟩

theorem spec_avsSharp {p q : ℕ} (hp : p.Prime) (pg : 3 ≤ p) {ε : ℝ} (he : 0 < ε)
    (hq : q.Prime) (large : rawSharpQ p ε ≤ q) :
    let b := Real.log (8 * (p : ℝ) * q) / Real.log p
    ∃ v : ℝ, rawSharpB p ε < v ∧ 0 < v ∧ rawScore v (2 * (p * q)) = 1 ∧
      (∀ t : ℝ, 0 < t → rawScore t (2 * (p * q)) = 1 → t = v) ∧
      0 < b - v ∧ b - v < ε ∧ b - v ≤ 18 * ((2 : ℝ) / 3) ^ b ∧
      |v - (b - (2 / 3 * ((2 : ℝ) / 3) ^ b + 5 / 2 * ((1 : ℝ) / 2) ^ b) / Real.log p)| ≤
        675 * (p : ℝ) ^ 2 * ((4 : ℝ) / 9) ^ b / Real.log p := by
  have hn := two_pq_ge_four_prime pg hq
  simpa only [rawSharpB_eq, rawSharpQ_eq, rawScore_eq_nScore _ hn] using
    avsSharp hp pg he hq large

-- === AV: Fixed p = 3 (6q) Family Uniqueness & Shape for All q >= 25,000 ===

theorem spec_avShape {q : ℕ} (hq : q.Prime) (big : 25000 ≤ q) :
    let n := 2 * (3 * q)
    ∃ v : ℝ, 1 / 2 < v ∧ rawScore v n = 1 ∧
      (∀ a : ℝ, 0 < a → a < v → 1 < rawScore a n) ∧
      (∀ a : ℝ, v < a → rawScore a n < 1) ∧
      StrictAntiOn (fun a => rawScore a n) (Set.Ici v) := by
  have hn : 4 ≤ 2 * (3 * q) := by omega
  have hEq : (fun a => rawScore a (2 * (3 * q))) = (fun a => nScore a (2 * (3 * q))) := by
    funext a
    exact rawScore_eq_nScore a hn
  simpa only [hEq, rawScore_eq_nScore _ hn] using avShape hq big

theorem spec_avUnique {q : ℕ} (hq : q.Prime) (big : 25000 ≤ q) :
    ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (3 * q)) = 1 := by
  have hn : 4 ≤ 2 * (3 * q) := by omega
  simpa only [rawScore_eq_nScore _ hn] using avUnique hq big

-- === AW: Universal Uniqueness & Shape for n >= 500,000 with q >= 1582 ===

theorem spec_awShape {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 1582 ≤ q) (sz : 500000 ≤ 2 * (p * q)) :
    let n := 2 * (p * q)
    ∃ v : ℝ, 1 / 2 < v ∧ rawScore v n = 1 ∧
      (∀ a : ℝ, 0 < a → a < v → 1 < rawScore a n) ∧
      (∀ a : ℝ, v < a → rawScore a n < 1) ∧
      StrictAntiOn (fun a => rawScore a n) (Set.Ici v) := by
  have hn := two_pq_ge_four pg le
  have hEq : (fun a => rawScore a (2 * (p * q))) = (fun a => nScore a (2 * (p * q))) := by
    funext a
    exact rawScore_eq_nScore a hn
  simpa only [hEq, rawScore_eq_nScore _ hn] using awShape hp hq pg le big sz

theorem spec_awUnique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 1582 ≤ q) (sz : 500000 ≤ 2 * (p * q)) :
    ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1 := by
  have hn := two_pq_ge_four pg le
  simpa only [rawScore_eq_nScore _ hn] using awUnique hp hq pg le big sz

-- === AU / AV: Observed Triangle Phase Transition & Exact Euler-Product Limit at a = 1/3 ===

theorem spec_auCritical {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    rawObs (1 / 3) (2 * (p * q)) ≤ 18432 := by
  rw [rawObs_eq_atObs]
  exact auCritical hp hq

theorem spec_auBelow {p : ℕ} (pg : 3 ≤ p) {a : ℝ} (ha : 0 ≤ a) (sm : a < 1 / 3)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      0 ≤ rawObs a (2 * p) / rawObs a (2 * (p * q)) ∧
      rawObs a (2 * p) / rawObs a (2 * (p * q)) < ε := by
  simpa only [rawObs_eq_atObs] using auBelow pg ha sm he

theorem spec_auBoundary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) :
    rawObs (1 / 3) (2 * p) / rawObs (1 / 3) (2 * (p * q)) ∈
      Set.Icc (1 / 36864 : ℝ) (1 - 1 / 73728) := by
  simpa only [rawObs_eq_atObs] using auBoundary hp hq pg

theorem spec_auAbove {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {a : ℝ} (ha : 1 / 3 ≤ a) :
    0 ≤ rawObs a (2 * (p * q)) - rawObs a (2 * p) ∧
    rawObs a (2 * (p * q)) - rawObs a (2 * p) ≤ 18432 * (1 / (2 * (q : ℝ))) ^ (2 * (a - 1 / 3)) := by
  simpa only [rawObs_eq_atObs] using auAbove hp hq ha

theorem spec_auShare {p : ℕ} (hp : p.Prime) (pg : 3 ≤ p) {a : ℝ} (ha : 1 / 3 < a)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      1 - ε < rawObs a (2 * p) / rawObs a (2 * (p * q)) ∧
      rawObs a (2 * p) / rawObs a (2 * (p * q)) ≤ 1 := by
  simpa only [rawObs_eq_atObs] using auShare hp pg ha he

theorem spec_avbCoexistence :
    let C := rawObs (1 / 3) 6
    let t := C / (C + rawLimitL3)
    0 < t ∧ t < 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      |C / rawObs (1 / 3) (6 * q) - t| < ε := by
  simpa only [rawObs_eq_atObs, rawLimitL3_eq] using avbCoexistence

theorem spec_avbuShareRate {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    let n := (↑(6 * q : ℕ) : ℝ)
    let C := rawObs (1 / 3) 6
    let scale := C / (rawObs (1 / 3) (6 * q) * (C + rawLimitL3))
    let e := C / rawObs (1 / 3) (6 * q) - C / (C + rawLimitL3)
    scale * (6 * Real.log n / (n ^ (1 / 3 : ℝ) * (∑' k : ℕ, 1 / (k : ℝ) ^ (5 / 3 : ℝ))) -
      (30 : ℝ) ^ (5 / 3 : ℝ) / n ^ (1 / 3 : ℝ)) ≤ e ∧
    e ≤ scale * ((4644 * (1 + Real.log n) + 1296) / n ^ (1 / 3 : ℝ)) := by
  simpa only [rawObs_eq_atObs, rawLimitL3_eq, avbuScale, avbZ] using avbuShareRate hq hq5

-- === Finite Prefix & Exact Reduction ===

theorem spec_aoqUpTo114 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (small : 2 * (p * q) ≤ 114) :
    ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1 := by
  have hn := two_pq_ge_four pg le
  simpa only [rawScore_eq_nScore _ hn] using aoqUpTo114 hp hq pg le small

theorem spec_atFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 114 < 2 * (p * q) →
      2 * (p * q) < 5000000 → ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1) := by
  have hL : (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1) ↔
      (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2 * (p * q)) = 1) := by
    constructor <;> intro h p q hp hq pg le <;> have hn := two_pq_ge_four pg le
    · simpa only [← rawScore_eq_nScore _ hn] using h p q hp hq pg le
    · simpa only [rawScore_eq_nScore _ hn] using h p q hp hq pg le
  have hR : (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 114 < 2 * (p * q) →
      2 * (p * q) < 5000000 → ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1) ↔
      (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 114 < 2 * (p * q) →
      2 * (p * q) < 5000000 → ∃! a : ℝ, 0 < a ∧ nScore a (2 * (p * q)) = 1) := by
    constructor <;> intro h p q hp hq pg le lo hi <;> have hn := two_pq_ge_four pg le
    · simpa only [← rawScore_eq_nScore _ hn] using h p q hp hq pg le lo hi
    · simpa only [rawScore_eq_nScore _ hn] using h p q hp hq pg le lo hi
  exact hL.trans (atgFiniteIff.trans hR.symm)

theorem spec_aucUpTo {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (small : 2 * (p * q) ≤ 182) :
    ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1 := by
  have hn := two_pq_ge_four pg le
  simpa only [rawScore_eq_nScore _ hn] using aucUpTo hp hq pg le small

theorem spec_aucFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 182 < 2 * (p * q) →
      2 * (p * q) < 5000000 → ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1) := by
  have hL : (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1) ↔
      (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2 * (p * q)) = 1) := by
    constructor <;> intro h p q hp hq pg le <;> have hn := two_pq_ge_four pg le
    · simpa only [← rawScore_eq_nScore _ hn] using h p q hp hq pg le
    · simpa only [rawScore_eq_nScore _ hn] using h p q hp hq pg le
  have hR : (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 182 < 2 * (p * q) →
      2 * (p * q) < 5000000 → ∃! a : ℝ, 0 < a ∧ rawScore a (2 * (p * q)) = 1) ↔
      (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 182 < 2 * (p * q) →
      2 * (p * q) < 5000000 → ∃! a : ℝ, 0 < a ∧ nScore a (2 * (p * q)) = 1) := by
    constructor <;> intro h p q hp hq pg le lo hi <;> have hn := two_pq_ge_four pg le
    · simpa only [← rawScore_eq_nScore _ hn] using h p q hp hq pg le lo hi
    · simpa only [rawScore_eq_nScore _ hn] using h p q hp hq pg le lo hi
  exact hL.trans (aucFiniteIff.trans hR.symm)

#print axioms rawObs_eq_atObs
#print axioms rawScore_eq_nScore
#print axioms spec_atShape
#print axioms spec_atUnique
#print axioms spec_atEscape
#print axioms spec_asWide
#print axioms spec_asLarge
#print axioms spec_auLaw
#print axioms spec_auIdentify
#print axioms spec_avsSharp
#print axioms spec_avShape
#print axioms spec_avUnique
#print axioms spec_awShape
#print axioms spec_awUnique
#print axioms spec_auCritical
#print axioms spec_auBelow
#print axioms spec_auBoundary
#print axioms spec_auAbove
#print axioms spec_auShare
#print axioms spec_avbCoexistence
#print axioms spec_avbuShareRate
#print axioms spec_aoqUpTo114
#print axioms spec_atFiniteIff
#print axioms spec_aucUpTo
#print axioms spec_aucFiniteIff

end PrimeAtlas.Spec
