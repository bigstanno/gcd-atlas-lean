import AVTail
import AJEdge
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

/-- Exact first three denominators followed by a paired Jordan tail. -/
theorem awuEdge (hn : 4 ≤ n) (even : n%2 = 0) :
    ahA (Icc 1 (n-1)) (3/8) ≤ 7/2 := by
  have ap : (0:ℝ) < 3/8 := by norm_num
  have tail := avtTail (m:=n-1) ap (by norm_num) (by decide : 1 ≤ 3) (by decide)
    (by omega) (by omega)
  have three : (131:ℝ)/100 ≤ (3:ℝ)^(1/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (4:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have cut : 1 / ((1-2*(3/8:ℝ)) * (↑(3:ℕ):ℝ)^(1-2*(3/8:ℝ))) ≤ 400/131 := by
    rw [one_div, inv_le_iff_one_le_mul₀ (by positivity)]
    norm_num
    linarith only [three]
  have rem : 0 ≤ 1 / ((1-2*(3/8:ℝ)) * (↑(n-1:ℕ):ℝ)^(1-2*(3/8:ℝ))) := by positivity
  have j1 : afJ (3/8) 1 = 1 := by simpa using afJSum ap (by decide : 0 < 1)
  have j2 : afJ (3/8) 2 ≤ 69/100 := by
    have u := (alJordan ap (by decide : 1 ≤ 2)).1
    have h : (2:ℝ)^(2*(3/8:ℝ)) ≤ 169/100 := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (4:ℕ)≠0)).mp
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    norm_num [alCoef] at u h
    linarith only [u,h]
  have j3 : afJ (3/8) 3 ≤ 13/10 := by
    have u := (alJordan ap (by decide : 1 ≤ 3)).1
    have h : (3:ℝ)^(2*(3/8:ℝ)) ≤ 23/10 := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (4:ℕ)≠0)).mp
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    norm_num [alCoef] at u h
    linarith only [u,h]
  have dec : Icc 1 (n-1) = insert 1 (insert 2 (insert 3 (Icc (3+1) (n-1)))) := by
    ext i
    simp only [mem_insert,mem_Icc]
    omega
  rw [ahA,dec,sum_insert (by simp),sum_insert (by simp),sum_insert (by simp),j1]
  norm_num at tail cut rem ⊢
  linarith only [tail,cut,inv_nonneg.mpr rem,j2,j3]

#print axioms awuEdge

end Pairing.Work.Growth
