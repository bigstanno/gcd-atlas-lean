import ACDiscrete

noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 1000000
attribute [local irreducible] aaG acNum acDenom
variable {m : ℕ}

/-- A sufficient test restricted to the interior observed squares. -/
def acProductTest (m : ℕ) : Prop :=
  ∀ y ∈ acXs m, (∃ x ∈ acXs m, x < y) → (∃ z ∈ acXs m, y < z) →
    acDenom m y ≤ acNum m y

instance (m : ℕ) : Decidable (acProductTest m) := by unfold acProductTest; infer_instance

private theorem acLogOrder {x y : ℕ} (hx : x ∈ acXs m) (hy : y ∈ acXs m) :
    Real.log x < Real.log y ↔ x < y := by
  rw [Real.log_lt_log_iff (Nat.cast_pos.mpr (acXsPos hx))
    (Nat.cast_pos.mpr (acXsPos hy)), Nat.cast_lt]

theorem acInteriorIff (hm : 2 ≤ m) : acInterior m ↔ acProductTest m := by
  constructor
  · rintro h y hy ⟨x,hx,xy⟩ ⟨z,hz,yz⟩
    have nn := h _ (acFromX.mpr ⟨y,hy,rfl⟩)
      ⟨_,acFromX.mpr ⟨x,hx,rfl⟩,(acLogOrder hx hy).mpr xy⟩
      ⟨_,acFromX.mpr ⟨z,hz,rfl⟩,(acLogOrder hy hz).mpr yz⟩
    exact le_of_not_gt fun lt => nn.not_gt ((acNeg hm (acXsPos hy)).mpr lt)
  · rintro h b hb ⟨a,ha,ab⟩ ⟨c,hc,bc⟩
    obtain ⟨x,hx,rfl⟩ := acFromX.mp ha
    obtain ⟨y,hy,rfl⟩ := acFromX.mp hb
    obtain ⟨z,hz,rfl⟩ := acFromX.mp hc
    have nn := h y hy ⟨x,hx,(acLogOrder hx hy).mp ab⟩ ⟨z,hz,(acLogOrder hy hz).mp bc⟩
    exact le_of_not_gt fun lt => nn.not_gt ((acNeg hm (acXsPos hy)).mp lt)

/-- Failure detects a negative interior square. Positive peaks on either side
are additional requirements in the exact five-sign criterion. -/
theorem acProductFails (hm : 2 ≤ m) (bad : ¬ acProductTest m) :
    ∃ s : ℕ, s^2 ∈ acXs m ∧ (∃ x ∈ acXs m, x < s^2) ∧
      (∃ z ∈ acXs m, s^2 < z) ∧ aaG m (Real.log (↑(s^2 : ℕ) : ℝ)) < 0 := by
  unfold acProductTest at bad
  push Not at bad
  obtain ⟨y,hy,l,r,lt⟩ := bad
  have neg := (acNeg hm (acXsPos hy)).mpr lt
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hy
  exact ⟨acRoot m i j,hy,l,r,neg⟩

theorem acProductUnique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (test : acProductTest (2*(p*q)-1)) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 := by
  have := Nat.mul_le_mul pg (pg.trans le)
  exact acUnique hp hq pg le ((acInteriorIff (by omega)).mpr test)

#print axioms acInteriorIff
#print axioms acProductFails
#print axioms acProductUnique
end Pairing.Work.Growth
