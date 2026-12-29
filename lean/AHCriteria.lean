import AHGroup
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 1800000
variable {n : ℕ} {a : ℝ} {K : Finset ℕ}

def ahInside (n : ℕ) := (Icc 1 (n-1)).filter (fun d => d ∣ n)
def ahNet (n : ℕ) (a : ℝ) (S : Finset ℕ) := ∑ d ∈ S, afPart (n-1) a d
def ahLoss (n : ℕ) (a : ℝ) :=
  ∑ d ∈ Icc 1 (n-1), max (-afPart (n-1) a d) 0
def ahDom (n : ℕ) (a : ℝ) (K : Finset ℕ) : Prop := ahLoss n a < ahNet n a K

theorem ahWorst (n : ℕ) (a : ℝ) (K : Finset ℕ) :
    ahDom n a K ↔ ∀ S ⊆ Icc 1 (n-1), 0 < ahNet n a K + ahNet n a S := by
  constructor
  · intro h S sub
    have hb : -ahNet n a S ≤ ahLoss n a := by
      rw [ahNet,← sum_neg_distrib]
      exact (sum_le_sum (s:=S) (fun d _ => le_max_left (-afPart (n-1) a d) 0)).trans
        (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _))
    unfold ahDom at h
    linarith only [h,hb]
  · intro h
    let S := (Icc 1 (n-1)).filter (fun d => afPart (n-1) a d < 0)
    have l : ahNet n a S = -ahLoss n a := by
      unfold S ahNet ahLoss
      rw [sum_filter,← sum_neg_distrib]
      refine sum_congr rfl fun d _ => ?_
      split
      · rw [max_eq_left (by linarith),neg_neg]
      · rw [max_eq_right (by linarith),neg_zero]
    have t := h S (filter_subset _ _)
    rw [l] at t
    unfold ahDom
    linarith only [t]

theorem ahToScore (hn : 4 ≤ n) (ha : 0 < a) (sub : K ⊆ Icc 1 (n-1))
    (h : ahDom n a K) : 1 < nScore a n := by
  rw [afPositiveIff ha hn, ← sum_sdiff sub, add_comm]
  exact (ahWorst n a K).mp h _ sdiff_subset

theorem ahSolve {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (h : ∀ a : ℝ, 1/2048 < a → a < aeCut q →
      ahDom (2*(p*q)) a (ahInside (2*(p*q)))) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  apply (aeGapIff hp hq pg le).mpr
  intro a l r
  have hn : 4 ≤ 2*(p*q) := by have := Nat.mul_le_mul pg (pg.trans le); omega
  exact ahToScore hn (by linarith) (filter_subset _ _) (h a l r)

#print axioms ahWorst
#print axioms ahSolve
end Pairing.Work.Growth
