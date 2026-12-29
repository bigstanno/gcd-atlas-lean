import ABList
import ABTail
import AAObstruction
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

attribute [local irreducible] aaCov abC acCert
variable {p q : ℕ}

theorem acCover : (List.range 23).all (fun p =>
    if Nat.ble 3 p && Nat.beq p.minFac p then
      (List.range 171).all (fun q =>
        if Nat.ble p q && Nat.beq q.minFac q && Nat.ble (2*(p*q)) 1023 then
          Nat.beq (2*(p*q)) 18 || acList.contains (2*(p*q))
        else true)
    else true) = true := by decide +kernel

theorem acSmall (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (lt : 2*(p*q) < 1024) (ne : 2*(p*q) ≠ 18) : 41/25 < abC (2*(p*q)-1) := by
  have pb : p < 23 := by
    by_contra! h
    have := Nat.mul_le_mul h (h.trans le)
    omega
  have qb : q < 171 := by
    have := Nat.mul_le_mul_right q pg
    omega
  have a := List.all_eq_true.mp acCover p (List.mem_range.mpr pb)
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, hp.minFac_eq, pg, and_self,
    ↓reduceIte] at a
  have b := List.all_eq_true.mp a q (List.mem_range.mpr qb)
  have lt' : 2*(p*q) ≤ 1023 := by omega
  simp only [Nat.beq_eq, hq.minFac_eq, le, lt', and_self,
    ↓reduceIte, Bool.or_eq_true, ne, false_or, List.contains_iff_mem] at b
  have test := List.all_eq_true.mp acAll (2*(p*q)) b
  have mn := Nat.mul_le_mul pg (pg.trans le)
  exact acCertified (m:=2*(p*q)-1) (by omega) (by omega) false test

theorem acEighteen : 0 < abC 17 ∧ abC 17 < 41/25 := by
  constructor
  · unfold abC
    exact div_pos aaCov18 (by norm_num)
  · exact acCertified (m:=17) (by decide) (by decide) true acTest18

/-- All other doubled products of odd primes have covariance above 1.64. -/
theorem acOthers (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (ne : 2*(p*q) ≠ 18) : 41/25 < abC (2*(p*q)-1) := by
  by_cases lt : 2*(p*q) < 1024
  · exact acSmall hp hq pg le lt ne
  have e : 2 ∣ 2*(p*q)-1+1 := by rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_right _ _
  exact lt_trans (by norm_num) (abTail (by omega) e)

/-- C(2pq) uses m=2pq-1 old labels. Equality holds exactly at n=18. -/
theorem abMinimum (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    abC 17 ≤ abC (2*(p*q)-1) ∧
      (abC (2*(p*q)-1) = abC 17 ↔ 2*(p*q) = 18) := by
  by_cases e : 2*(p*q) = 18
  · rw [e]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
  have strict := acEighteen.2.trans (acOthers hp hq pg le e)
  exact ⟨strict.le, iff_of_false strict.ne' e⟩

theorem abPositive (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    0 < aaCov (2*(p*q)-1) := by
  have pos := acEighteen.1.trans_le (abMinimum hp hq pg le).1
  have a := Nat.mul_le_mul pg (pg.trans le)
  have b : (1:ℝ) < ((2*(p*q)-1:ℕ):ℝ) := by exact_mod_cast (show 1 < 2*(p*q)-1 by omega)
  unfold abC at pos
  by_contra! nonpos
  exact pos.not_ge (div_nonpos_of_nonpos_of_nonneg nonpos
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr b.le)))

/-- Graph-indexed covariance. Only used at graph sizes n ≥ 3. -/
def abCovariance (n : ℕ) : ℝ := abC (n-1)

theorem abMinimumGraph (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    abCovariance 18 ≤ abCovariance (2*p*q) ∧
    (abCovariance (2*p*q) = abCovariance 18 ↔ p = 3 ∧ q = 3) := by
  rw [Nat.mul_assoc]
  refine ⟨(abMinimum hp hq pg le).1, (abMinimum hp hq pg le).2.trans ?_⟩
  constructor
  · intro h
    have := Nat.mul_le_mul_right q pg
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

#print axioms abMinimumGraph
open Board
/-- Two positive ties would require the four-alternation obstruction. -/
theorem abNeedsFour (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {a b : ℝ} (ap : 0 < a) (lt : a < b)
    (ea : nScore a (2*(p*q)) = 1) (eb : nScore b (2*(p*q)) = 1) :
    a < 1 ∧ AAFour (2*(p*q)-1) := by
  obtain ⟨lo,h⟩ := aaDouble hp hq pg le ap lt ea eb
  exact ⟨lo,h.resolve_left (not_lt.mpr (abPositive hp hq pg le).le)⟩

theorem abUniqueOfNoFour (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (few : ¬ AAFour (2*(p*q)-1)) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 :=
  aaSufficient hp hq pg le (abPositive hp hq pg le).le few

#print axioms abNeedsFour
#print axioms abUniqueOfNoFour
#print axioms acCover
#print axioms acSmall
#print axioms acEighteen
#print axioms acOthers
#print axioms abMinimum
#print axioms abPositive
end Pairing.Work.Growth
