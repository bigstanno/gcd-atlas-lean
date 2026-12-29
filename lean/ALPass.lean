import ALBoxes
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

def alLP (n d : ℕ) (l r : alTab) := l.b^2 * r.k^2 * alLoP n d l
def alHN (n d : ℕ) (l r : alTab) := r.b^2 * l.k^2 * alHiN n d r
def alLoss (n d : ℕ) (l r : alTab) := alHN n d l r - alLP n d l r
def alCost (n : ℕ) (l r : alTab) :=
  ((List.range (n-1)).map fun i => alLoss n (i+1) l r).sum
def alTick (i : ℕ) := if i=0 then 1 else i*32
def alPass (n q i : ℕ) (l r : alTab) : Bool :=
  alValid n l && (alValid n r &&
    (decide (l.k*2048 = alTick i*l.b) && (decide (r.k*2048 = alTick (i+1)*r.b) &&
    decide (alHN n 1 l r + alHN n q l r + alCost n l r < alLP n 1 l r + alLP n q l r))))

def alRow (n q i : ℕ) := ∃ l r : alTab, alPass n q i l r = true

theorem alTotal (n : ℕ) (l r : alTab) :
    (alCost n l r : ℝ) = ∑ d ∈ Icc 1 (n-1), (alLoss n d l r:ℝ) := by
  suffices h : ∀ m : ℕ, ((((List.range m).map fun i => alLoss n (i+1) l r).sum:ℕ):ℝ) =
      ∑ d ∈ Icc 1 m, (alLoss n d l r:ℝ) from h (n-1)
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

#print axioms alTotal
end Pairing.Work.Growth
