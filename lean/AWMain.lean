import AWMLow
import AWOCore
import AWUHigh
import AWLMiddle
import ATGSplit
import AVMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

attribute [local irreducible] nScore atgQs

theorem awBelow (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 1582 ≤ q) (sz : 500000 ≤ 2*(p*q)) (ha : 0 < a) (hi : a ≤ 1/2) :
    1 < nScore a (2*(p*q)) := by
  rcases le_total 5000000 (2*(p*q)) with large|cap
  · exact atBelow hp hq pg le large ha hi
  rcases le_total a (1/4) with lo|lo
  · exact awmLow hp hq pg le (by omega) sz cap ha lo
  rcases eq_or_ne p 3 with rfl|ne
  · exact avBelow hq (by omega) ha hi
  have pg5 : 5 ≤ p := by
    have np : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
    omega
  rcases le_total a (3/8) with mid|mid
  · exact awlMiddle hp hq pg le sz cap lo mid
  exact atOfCore hp.pos hq.pos (by omega)
    ((awuHigh hp hq pg le sz big mid hi).trans_le (awoCore hp pg5 le sz big mid hi))

theorem awShape (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 1582 ≤ q) (sz : 500000 ≤ 2*(p*q)) :
    let n := 2*(p*q)
    ∃ v : ℝ, 1/2 < v ∧ nScore v n = 1 ∧
      (∀ a : ℝ, 0 < a → a < v → 1 < nScore a n) ∧
      (∀ a : ℝ, v < a → nScore a n < 1) ∧
      StrictAntiOn (fun a => nScore a n) (Set.Ici v) := by
  intro n
  obtain ⟨v,h⟩ := atjHalfPair hp hq pg le big
  refine ⟨v,h.1,h.2.1,?_,h.2.2.2⟩
  intro a ap lt
  rcases le_total a (1/2) with u|u
  · exact awBelow hp hq pg le big sz ap u
  · exact h.2.2.1 a u lt

theorem awUnique (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 1582 ≤ q) (sz : 500000 ≤ 2*(p*q)) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  obtain ⟨v,lv,tie,before,after,_⟩ := awShape hp hq pg le big sz
  refine ⟨v,⟨by linarith,tie⟩,?_⟩
  rintro a ⟨ap,eq⟩
  exact le_antisymm (le_of_not_gt fun gt => (after a gt).ne eq)
    (le_of_not_gt fun lt => (before a ap lt).ne' eq)

def awRemaining (p : ℕ) : Prop :=
  ∀ q ∈ (atgQs p).filter (fun q => 2*(p*q) < 500000),
    ∀ a : ℝ, 1/512 < a → a < 1/2 → 1 < nScore a (2*(p*q))

theorem awFixedIff (hp : p.Prime) (pg : 3 ≤ p) :
    atgFixed p ↔ awRemaining p := by
  constructor
  · exact fun f q h => f q (mem_filter.mp h).1
  intro f q h a al au
  rcases lt_or_ge (2*(p*q)) 500000 with low|high
  · exact f q (mem_filter.mpr ⟨h,low⟩) a al au
  obtain ⟨hq,le,big,_⟩ := (atgQMem pg).mp h
  exact awBelow hp hq pg le big high (by linarith) au.le

#print axioms awBelow
#print axioms awShape
#print axioms awUnique
#print axioms awFixedIff
end Pairing.Work.Growth
