import AVTail
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

variable {k d : ℕ} {w b h : ℝ}

/-- Compare the actual centered contribution at d. No grouping by the
quotient or square-root restriction on d is needed. -/
theorem avmCredit (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a) (au : 2*a < 1)
    (lead : (1-w^2)*amMass n a ≤ ahLead n a)
    (row : b^2 * amMass n a ≤ ((d:ℝ)*(1-2*a))^2 * ahQ n (ahL n d a (2*a))) :
    (afJ a d/(d:ℝ)^2) * ((b^2-w^2)*amMass n a) ≤ ahMult n a * afPart (n-1) a d := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have ua : 0 < 1-a := by linarith
  have x : (d:ℝ)^2 * ahQ n (ahX n d a) ≤ (n:ℝ)^2 / (1-a)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ahXHi hn hd ap au]
  have z := mul_le_mul_of_nonneg_left x (mul_nonneg (sq_nonneg (1-2*a)) (ahVPos hn a))
  change (1-w^2)*amMass n a ≤ amMass n a - _ at lead
  rw [ahMult,mul_assoc,ahScale hn]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have t : (b^2-w^2)*amMass n a ≤ ((d:ℝ)*(1-2*a))^2 *
      (ahQ n (ahL n d a (2*a)) - ahV n a * ahQ n (ahX n d a)) := by
    linarith only [lead,row,z]
  linarith only [mul_le_mul_of_nonneg_left t (afJPos ap hd).le]

theorem avmScore (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : (1-w^2)*amMass n a ≤ ahLead n a)
    (kp : 1 ≤ k) (kn : k ≤ n-1)
    (first : b^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)))
    (rows : ∀ d, 1 ≤ d → d ≤ k → w^2 * amMass n a ≤
      ((d:ℝ)*(1-2*a))^2 * ahQ n (ahL n d a (2*a)))
    (tail : ∑ i ∈ Icc (k+1) (n-1), afJ a i / (i:ℝ)^2 ≤ h)
    (win : (1+h)*w^2 < b^2) : 1 < nScore a n := by
  have u := amMassPos hn ap
  have bd := asmCredit hn ap au lead first
  have mid : 0 ≤ ∑ i ∈ Icc 2 k, ahMult n a * afPart (n-1) a i := by
    refine sum_nonneg fun i hi => ?_
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    simpa only [sub_self,zero_mul,mul_zero] using
      avmCredit hn (by omega : 1 ≤ i) ap au lead (rows i (by omega) r)
  have z := sum_le_sum (s:=Icc (k+1) (n-1)) (fun i hi => by
    have ii := (mem_Icc.mp hi).1
    have hd : 1 ≤ i := by omega
    have nz : (0:ℝ)^2 * amMass n a ≤ ((i:ℝ)*(1-2*a))^2 * ahQ n (ahL n i a (2*a)) := by
      rw [zero_pow (by decide : 2 ≠ 0),zero_mul]
      apply mul_nonneg (sq_nonneg _)
      refine ahQNonneg fun j => ?_
      unfold ahL ahPower
      split <;> positivity
    exact avmCredit hn hd ap au lead nz)
  rw [← sum_mul] at z
  have eq : Icc 1 (n-1) = insert 1 (Icc 2 k ∪ Icc (k+1) (n-1)) := by
    ext i
    simp only [mem_Icc,mem_union,mem_insert]
    omega
  have dis : Disjoint (Icc 2 k) (Icc (k+1) (n-1)) := by
    rw [disjoint_left]
    intro i hi hj
    rw [mem_Icc] at hi hj
    omega
  rw [afPositiveIff ap hn]
  apply pos_of_mul_pos_right _ (show 0 ≤ ahMult n a by unfold ahMult; positivity)
  rw [mul_sum,eq,sum_insert (by simp; omega),sum_union dis]
  linarith only [bd,mid,z,mul_lt_mul_of_pos_right win u,
    mul_le_mul_of_nonneg_right tail (mul_nonneg (sq_nonneg w) u.le)]

#print axioms avmCredit
#print axioms avmScore

end Pairing.Work.Growth
