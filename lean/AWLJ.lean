import AWLRow
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q d k : ℕ} {a : ℝ}

variable {x y : ℝ}

/-- Two cumulative blocks of extra credit. -/
def awlJ (a x y : ℝ) : Prop :=
  x ≤ ∑ d ∈ Icc 2 3, afJ a d/(d:ℝ)^2 ∧
  y ≤ ∑ d ∈ Icc 4 7, afJ a d/(d:ℝ)^2

theorem awlZero (ap : 0 < a) : awlJ a 0 0 := by
  unfold awlJ
  refine ⟨?_,?_⟩
  all_goals
    refine sum_nonneg fun i hi => ?_
    have := (mem_Icc.mp hi).1
    exact div_nonneg (afJPos ap (by omega)).le (sq_nonneg _)

private theorem awlPrime (hp : p.Prime) (lo : 7/10 ≤ 2*a)
    (xp : 0 ≤ x) (cert : x^10 ≤ (p:ℝ)^7) : x-1 ≤ afJ a p := by
  rw [avmJPrime hp (by linarith)]
  exact sub_le_sub (amRoot (by exact_mod_cast hp.one_lt.le) xp 7 10 (by decide)
    cert (by push_cast; exact lo)) le_rfl

theorem awlSeven (lo : 7/10 ≤ 2*a) : awlJ a (28/100) (14/100) := by
  have ap : 0 < a := by linarith
  unfold awlJ
  constructor
  · rw [show Icc 2 3 = ({2,3}:Finset ℕ) by decide]
    norm_num
    linarith only [awlPrime Nat.prime_two lo (by norm_num : (0:ℝ) ≤ 1.624) (by norm_num),
      awlPrime Nat.prime_three lo (by norm_num : (0:ℝ) ≤ 2.157) (by norm_num)]
  · rw [show Icc 4 7 = ({4,5,6,7}:Finset ℕ) by decide]
    norm_num
    linarith only [awlPrime (by decide : Nat.Prime 5) lo (by norm_num : (0:ℝ) ≤ 3.085) (by norm_num),
      awlPrime (by decide : Nat.Prime 7) lo (by norm_num : (0:ℝ) ≤ 3.904) (by norm_num),
      afJPos ap (by decide : 0 < 4),afJPos ap (by decide : 0 < 6)]

#print axioms awlSeven
#print axioms awlZero

end Pairing.Work.Growth
