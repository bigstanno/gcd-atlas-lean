import ATMain
import ATGSmall
noncomputable section
namespace Pairing.Work.Growth
open Board
attribute [local irreducible] nScore atgSmall asfPrimes atgQs
set_option maxHeartbeats 2400000

def atgStart (q : ℕ) : ℝ := if 256 ≤ q then 1/512 else 1/1024
def atgStop (q : ℕ) : ℝ := if 1582 ≤ q then 1/2 else 1

theorem atgGapIff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    (∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
      ∀ a : ℝ, atgStart q < a → a < atgStop q → 1 < nScore a (2*(p*q)) := by
  have lb : 1/2048 < atgStart q := by unfold atgStart; split <;> norm_num
  have ub : atgStop q ≤ aeCut q := by
    unfold atgStop aeCut
    by_cases h : 4096 ≤ q
    · rw [ite_eq_left h,ite_eq_left (by omega : 1582 ≤ q)]
    · rw [ite_eq_right h]; split <;> norm_num
  constructor
  · exact fun u a lo hi => (aeGapIff hp hq pg le).mp u a (lb.trans lo) (hi.trans_le ub)
  intro mid
  have tail : ∃ v, ZShape (2*(p*q)) (atgStop q) v := by
    unfold atgStop
    split
    · exact atjHalfPair hp hq pg le (by assumption)
    · obtain ⟨v,h,_⟩ := (zEvery hp hq pg le).2.2
      exact ⟨v,h⟩
  obtain ⟨v,hv⟩ := tail
  have sp : 0 < atgStop q := by unfold atgStop; split <;> norm_num
  refine ⟨v,⟨sp.trans hv.1,hv.2.1⟩,?_⟩
  rintro a ⟨ha,eq⟩
  rcases le_or_gt a (atgStart q) with l|l
  · unfold atgStart at l
    split at l
    · exact False.elim ((asLarge hp hq pg le (by assumption) ha l).ne' eq)
    · exact False.elim ((asWide hp hq pg le ha l).ne' eq)
  rcases lt_or_ge a (atgStop q) with r|r
  · exact False.elim ((mid a l r).ne' eq)
  exact (zRootOnly hv a r).mp eq

def atgLong : Prop :=
  ∀ t ∈ atgSmall, ∀ a : ℝ, atgStart t.2 < a → a < 1 → 1 < nScore a (2*(t.1*t.2))

def atgFixed (p : ℕ) : Prop :=
  ∀ q ∈ atgQs p, ∀ a : ℝ, 1/512 < a → a < 1/2 → 1 < nScore a (2*(p*q))

theorem atgSplit :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 114 < 2*(p*q) →
      2*(p*q) < 5000000 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (atgLong ∧ ∀ p ∈ asfPrimes 1582, atgFixed p) := by
  constructor
  · intro h
    constructor
    · rintro ⟨p,q⟩ t
      obtain ⟨hp,hq,pg,le,small,lower,upper⟩ := (atgSmallMem (p:=p) (q:=q)).mp t
      have b := (atgGapIff hp hq pg le).mp (h p q hp hq pg le lower upper)
      rw [atgStop,ite_eq_right (not_le.mpr small)] at b
      exact b
    · intro p mem q t
      obtain ⟨hp,hq,pg,le,large,lower,upper⟩ := atgLarge.mp ⟨mem,t⟩
      have b := (atgGapIff hp hq pg le).mp (h p q hp hq pg le lower upper)
      rw [atgStop,ite_eq_left large,atgStart,ite_eq_left (by omega : 256 ≤ q)] at b
      exact b
  · rintro ⟨s,g⟩ p q hp hq pg le lower upper
    apply (atgGapIff hp hq pg le).mpr
    rcases lt_or_ge q 1582 with small|large
    · rw [atgStop,ite_eq_right (not_le.mpr small)]
      exact s (p,q) ((atgSmallMem (p:=p) (q:=q)).mpr ⟨hp,hq,pg,le,small,lower,upper⟩)
    · rw [atgStop,ite_eq_left large,atgStart,ite_eq_left (by omega : 256 ≤ q)]
      obtain ⟨mem,t⟩ := atgLarge.mpr ⟨hp,hq,pg,le,large,lower,upper⟩
      exact g p mem q t

#print axioms atgGapIff
#print axioms atgSplit
end Pairing.Work.Growth
