import AMMain

noncomputable section
namespace Pairing.Work.Growth
open Finset

private theorem anProject {d : ℕ} (m : ℕ) (f : ℕ → ℝ)
    (z : ∀ i, ¬ d ∣ i+1 → f i = 0) :
    (∑ i ∈ range m, f i) = ∑ i ∈ range (m/d), f (d*(i+1)-1) := by
  rw [← abHitSum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : d ∣ i+1
  · simp [abHit,h]
  · simp [z i h]

private theorem anDiag (n : ℕ) (f : ℕ → ℝ) :
    ahQ n f = (∑ i ∈ range (n-1), f i)^2 - ∑ i ∈ range (n-1), f i^2 :=
  (Study03.cross_eq (n-1) f).symm

/-- Restrict the ordered off-diagonal product to the progression of old
labels divisible by d. Both sums use the same one-based label convention. -/
theorem anReindex {n d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ)
    (z : ∀ i, ¬ d ∣ i+1 → f i = 0) :
    ahQ n f = ahQ ((n-1)/d+1) (fun i => f (d*(i+1)-1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd)
  have zs : ∀ i, ¬ (k+1) ∣ i+1 → f i ^ 2 = 0 := by
    intro i h
    simp [z i h]
  rw [anDiag,anDiag,Nat.add_sub_cancel,anProject (n-1) f z,
      anProject (n-1) (fun i => f i ^ 2) zs]

/-- Only the common part of d and n affects the incoming gcd, including
when i introduces further factors shared with either label. -/
theorem anGcd {n d : ℕ} (g : ℕ) (eq : Nat.gcd d n = g) (i : ℕ) :
    Nat.gcd (d*i) n = Nat.gcd (g*i) n := by
  rw [← eq,← Nat.gcd_mul_right d i n,Nat.gcd_assoc,Nat.gcd_mul_right_left]

#print axioms anReindex
#print axioms anGcd
end Pairing.Work.Growth
