import AFEdge
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2000000
variable {n m : ℕ} {a : ℝ}

def afPart (m : ℕ) (a : ℝ) (d : ℕ) : ℝ :=
  afJ a d * ∑ k ∈ acPairs m, afMask a d k * (aeV a k - aeAvg (acPairs m) (aeV a))

theorem afSplit (ha : 0 < a) (m : ℕ) :
    aeCov (acPairs m) (aeW a) (aeV a) =
      (∑ d ∈ Icc 1 m, afPart m a d) / (acPairs m).card := by
  have eq : ∑ d ∈ Icc 1 m, afPart m a d =
      ∑ k ∈ acPairs m, aeW a k * (aeV a k - aeAvg (acPairs m) (aeV a)) := by
    simp only [afPart,mul_sum,afEdge ha,sum_mul,mul_assoc]
    exact sum_comm
  rw [eq]
  simp only [aeCov,aeAvg,mul_sub,sum_sub_distrib,← sum_mul,sub_div]
  ring

theorem afPositiveIff (ha : 0 < a) (hn : 4 ≤ n) :
    1 < nScore a n ↔ 0 < ∑ d ∈ Icc 1 (n-1), afPart (n-1) a d := by
  have h : (0:ℝ) < (acPairs (n-1)).card := by
    rw [aeCard]; exact aePop (by omega)
  rw [aeScoreIff a hn,afSplit ha,lt_div_iff₀ h,zero_mul]

theorem afDominance (ha : 0 < a) (hn : 4 ≤ n) :
    1 < nScore a n ↔
    (∑ d ∈ Icc 1 (n-1), max (-afPart (n-1) a d) 0) <
      ∑ d ∈ Icc 1 (n-1), max (afPart (n-1) a d) 0 := by
  rw [afPositiveIff ha hn]
  conv_rhs => rw [← sub_pos,← sum_sub_distrib]
  have eq (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,max_eq_left (by linarith)]; ring
    · rw [max_eq_left h,max_eq_right (by linarith)]; ring
  simp only [eq]

#print axioms afDominance
end Pairing.Work.Growth
