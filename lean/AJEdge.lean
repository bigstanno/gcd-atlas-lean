import AJConvexBase
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {n d : ℕ} {a : ℝ}

theorem ajEdge (n : ℕ) (ha : 0 < a) :
    ((n:ℝ)^a)^2 * (∑ k ∈ acPairs (n-1), aeW a k) =
      ∑ d ∈ Icc 1 (n-1), afJ a d * ahQ n (ahX n d a) := by
  simp only [ahQFin,afEdge ha,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro k _
  rw [afMaskEq,ahXeq,ahXeq]
  ring

theorem ajEdgeBound (hn : 4 ≤ n) (ha : 0 < a) (au : 2*a < 1) :
    (1-a)^2 * (((n:ℝ)^a)^2 * ∑ k ∈ acPairs (n-1), aeW a k) ≤
      ahA (Icc 1 (n-1)) a * (n:ℝ)^2 := by
  rw [ajEdge n ha,ahA,mul_sum,sum_mul]
  apply sum_le_sum
  intro d hd
  have dp := (mem_Icc.mp hd).1
  have pd : (0:ℝ) < d := by exact_mod_cast dp
  have t := mul_le_mul_of_nonneg_left (ahXHi hn dp ha au) (afJPos ha dp).le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [t]

theorem ajNullBound (hn : 4 ≤ n) (ha : 0 < a) (au : 2*a < 1) :
    ((n:ℝ)^a)^6 * ajNull n a * ((1-a)^4 * ahPop n) ≤
      ahA (Icc 1 (n-1)) a * (n:ℝ)^2 * ((n:ℝ)*ahB n a)^2 := by
  have v := ahVHi hn ha au
  have h : ahQ n (ahL n 1 a a) = ((n:ℝ)^a)^4 * aeAvg (acPairs (n-1)) (aeV a) * ahPop n :=
    (div_eq_iff (ahPopPos hn).ne').mp (ahVscale hn a)
  rw [h] at v
  have vl := ahHighMeanV (n-1) a
  have pp := ahPopPos hn
  have e := ajEdgeBound hn ha au
  have wp : 0 ≤ ∑ k ∈ acPairs (n-1), aeW a k := by
    apply sum_nonneg
    intro k _
    rw [aeW,Halves.power]
    exact Real.rpow_nonneg (Study03.kn _ _).le _
  have hprod := mul_le_mul e v (by positivity) (le_trans (by positivity) e)
  refine le_trans (le_of_eq ?_) hprod
  unfold ajNull
  ring
#print axioms ajNullBound
end Pairing.Work.Growth
