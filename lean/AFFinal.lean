import ACShape
import AFExample
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 1800000
attribute [local irreducible] nScore afPart
variable {p q : ℕ} {a : ℝ}

def afRest (p q : ℕ) (a : ℝ) :=
  ∑ d ∈ (((Icc 1 (2*(p*q)-1)).erase q).erase (2*q)), afPart (2*(p*q)-1) a d

theorem afBalance (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (ha : 0 < a) (ua : a ≤ 1) :
    let m := 2*(p*q)-1
    0 < afPart m a q ∧ 0 < afPart m a (2*q) ∧
    (1 < nScore a (2*(p*q)) ↔ -afRest p q a < afPart m a q + afPart m a (2*q)) := by
  intro m
  refine ⟨afQPositive hp hq pg le ha ua,afTwoQPositive hp hq pg le ha ua,?_⟩
  have big : 3*q ≤ p*q := Nat.mul_le_mul_right _ pg
  have h : q ∈ Icc 1 m := mem_Icc.mpr (by unfold m; omega)
  have t : 2*q ∈ (Icc 1 m).erase q :=
    mem_erase.mpr ⟨by omega,mem_Icc.mpr (by unfold m; omega)⟩
  rw [afPositiveIff ha (by omega),← add_sum_erase _ _ h,← add_sum_erase _ _ t]
  change 0 < afPart m a q + (afPart m a (2*q) + afRest p q a) ↔ _
  constructor <;> intro h1 <;> linarith only [h1]

theorem afOpenInterval (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    (∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1) ↔
      ∀ a : ℝ, 1/2048 < a → a < aeCut q →
        -afRest p q a < afPart (2*(p*q)-1) a q + afPart (2*(p*q)-1) a (2*q) := by
  rw [aeGapIff hp hq pg le]
  refine forall_congr' fun a => forall_congr' fun l => forall_congr' fun r => ?_
  exact (afBalance hp hq pg le ((by norm_num : (0:ℝ)<1/2048).trans l)
    (r.le.trans (by unfold aeCut; split <;> norm_num))).2.2

theorem afUpTo30 (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (hn : 2*(p*q) ≤ 30) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 := by
  have pp : p = 3 := by
    by_contra! ne
    have := Nat.mul_le_mul (show 4 ≤ p by omega) (show 4 ≤ q by omega)
    omega
  subst p
  have h : q = 3 ∨ q = 5 := by
    have ne : q ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hq)
    omega
  rcases h with rfl | rfl
  · exact acUnique18
  · exact afUnique30

#print axioms afUpTo30
#print axioms afOpenInterval
end Pairing.Work.Growth
