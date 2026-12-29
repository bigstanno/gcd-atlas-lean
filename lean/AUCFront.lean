import ATLink
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2500000
attribute [local irreducible] nScore asfPrimes atgSmall

def aucOpen (N : ℕ) := atgSmall.filter (fun t => N < 2*(t.1*t.2))

def aucLong (N : ℕ) : Prop :=
  ∀ t ∈ aucOpen N, ∀ a : ℝ, atgStart t.2 < a → a < 1 → 1 < nScore a (2*(t.1*t.2))

/-- Count only the removed prime pairs in a small square. -/
def aucRemoved (N B : ℕ) :=
  ((range B) ×ˢ (range B)).filter (fun t =>
    t.1.Prime ∧ t.2.Prime ∧ 3 ≤ t.1 ∧ t.1 ≤ t.2 ∧ 114 < 2*(t.1*t.2) ∧ 2*(t.1*t.2) ≤ N)

theorem aucCard {N B : ℕ} (hb : B ≤ 1582) (hh : N < 6*B) :
    (aucOpen N).card + (aucRemoved N B).card = 30865 := by
  have eq : aucRemoved N B = atgSmall.filter (fun t => ¬ N < 2*(t.1*t.2)) := by
    ext ⟨p,q⟩
    simp only [aucRemoved,mem_filter,mem_product,mem_range,atgSmallMem]
    constructor
    · rintro ⟨⟨_,b⟩,hp,hq,pg,le,lower,upper⟩
      exact ⟨⟨hp,hq,pg,le,by omega,lower,by omega⟩,by omega⟩
    · rintro ⟨⟨hp,hq,pg,le,_,lower,_⟩,upper⟩
      have := Nat.mul_le_mul_right q pg
      exact ⟨⟨by omega,by omega⟩,hp,hq,pg,le,lower,by omega⟩
  rw [aucOpen,eq,card_filter_add_card_filter_not,atgSmallCard]

/-- Removing a certified initial segment preserves the short-interval families. -/
theorem aucSplit (N : ℕ)
    (small : ∀ {p q : ℕ}, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 2*(p*q) ≤ N →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (aucLong N ∧ ∀ p ∈ asfPrimes 1582, atgFixed p) := by
  rw [atgFixedIff]
  refine and_congr_left fun _ => ⟨fun h t ht => h t (mem_filter.mp ht).1,?_⟩
  rintro h ⟨p,q⟩ t
  rcases lt_or_ge N (2*(p*q)) with hi|lo
  · exact h (p,q) (mem_filter.mpr ⟨t,hi⟩)
  obtain ⟨hp,hq,pg,le,u,_,_⟩ := (atgSmallMem (p:=p) (q:=q)).mp t
  have b := (atgGapIff hp hq pg le).mp (small hp hq pg le lo)
  rw [atgStop,ite_eq_right (not_le.mpr u)] at b
  exact b

#print axioms aucCard
#print axioms aucSplit
end Pairing.Work.Growth
