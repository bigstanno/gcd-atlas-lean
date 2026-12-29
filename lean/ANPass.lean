import ALPass
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

def anCheck (n : ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ i : Fin (n-1), let d := i.val+1; d ≤ R d ∧ R d ≤ n-1 ∧ (n-1)/d = (n-1)/(R d) ∧
                     Nat.gcd (R d) n ∣ Nat.gcd d n ∧ (d=1 → R d=1)

def anCost (n : ℕ) (R : ℕ → ℕ) (l r : alTab) :=
  ((List.range (n-1)).map fun i => alLoss n (R (i+1)) l r).sum

def anPass (n q i : ℕ) (R : ℕ → ℕ) (l r : alTab) : Bool :=
  alValid n l && (alValid n r &&
    (decide (l.k*2048 = alTick i*l.b) && (decide (r.k*2048 = alTick (i+1)*r.b) &&
    decide (alHN n 1 l r + alHN n q l r + anCost n R l r < alLP n 1 l r + alLP n q l r))))

def anRow (n q i : ℕ) (R : ℕ → ℕ) := ∃ l r : alTab, anPass n q i R l r = true

theorem anTotal (n : ℕ) (R : ℕ → ℕ) (l r : alTab) :
    (anCost n R l r : ℝ) = ∑ d ∈ Icc 1 (n-1), (alLoss n (R d) l r:ℝ) := by
  suffices h : ∀ m : ℕ, ((((List.range m).map fun i => alLoss n (R (i+1)) l r).sum:ℕ):ℝ) =
      ∑ d ∈ Icc 1 m, (alLoss n (R d) l r:ℝ) from h (n-1)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have e : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [List.range_succ,List.map_append,List.sum_append,Nat.cast_add,ih,e,
      sum_insert (by simp),add_comm]
    simp

#print axioms anTotal
end Pairing.Work.Growth
