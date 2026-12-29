import ANNegative
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

def anPred (k b t : ℕ) (u v : ℕ → ℕ) (i : ℕ) :=
  decide (0 < u i ∧ 0 < v i ∧
    (alDigit t i)^b * (v i)^k ≤ alD^b * (u i)^k ∧
    alD^b * (u i)^k ≤ (alDigit t i + 1)^b * (v i)^k)

def anSlice (s r k b t : ℕ) (u v : ℕ → ℕ) :=
  (List.range r).all fun i => anPred k b t u v (s+i)

theorem anOkAppend {s r k b t : ℕ} {u v : ℕ → ℕ}
    (left : alOK s k b t u v = true) (right : anSlice s r k b t u v = true) :
    alOK (s+r) k b t u v = true := by
  unfold alOK
  rw [List.range_add,List.all_append,List.all_map,Bool.and_eq_true]
  exact ⟨left,right⟩

theorem anAdd {g : ℕ → ℕ} (s r : ℕ) :
    alIntSum (s+r) g = alIntSum s g + alIntSum r (fun i => g (s+i)) := by
  unfold alIntSum
  rw [List.range_add,List.map_append,List.sum_append,List.map_map]
  rfl

#print axioms anOkAppend
#print axioms anAdd
end Pairing.Work.Growth
