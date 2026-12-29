import AWLJ
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q d k : ℕ} {a : ℝ}

variable {w b h x y f g : ℝ}

private theorem awlBlock {i j : ℕ} (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : (1-w^2)*amMass n a ≤ ahLead n a)
    (ii : 1 ≤ i) (mass : x ≤ ∑ d ∈ Icc i j, afJ a d/(d:ℝ)^2)
    (gain : w^2 ≤ b^2)
    (rows : ∀ d : ℕ, 1 ≤ d → d ≤ j → b^2 * amMass n a ≤
      ((d:ℝ)*(1-2*a))^2 * ahQ n (ahL n d a (2*a))) :
    x*((b^2-w^2)*amMass n a) ≤ ∑ d ∈ Icc i j, ahMult n a * afPart (n-1) a d := by
  refine (mul_le_mul_of_nonneg_right mass
    (mul_nonneg (sub_nonneg.mpr gain) (amMassPos hn ap).le)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨l,u⟩ := mem_Icc.mp hd
  exact avmCredit hn (ii.trans l) ap au lead (rows d (ii.trans l) u)

/-- The first row pays for the deficit of the tail with contributions
from two further blocks. The certificate undercounts rows 4 and 6. -/
theorem awlScore (hn : 4 ≤ n) (ap : 0 < a) (au : 2*a < 1)
    (lead : (1-w^2)*amMass n a ≤ ahLead n a)
    (kp : 7 ≤ k) (kn : k ≤ n-1)
    (first : b^2 * amMass n a ≤ (1-2*a)^2 * ahQ n (ahL n 1 a (2*a)))
    (j : awlJ a x y) (fg : w^2 ≤ f^2) (gg : w^2 ≤ g^2)
    (front : ∀ d : ℕ, 1 ≤ d → d ≤ 3 → f^2 * amMass n a ≤
      ((d:ℝ)*(1-2*a))^2 * ahQ n (ahL n d a (2*a)))
    (nexts : ∀ d : ℕ, 1 ≤ d → d ≤ 7 → g^2 * amMass n a ≤
      ((d:ℝ)*(1-2*a))^2 * ahQ n (ahL n d a (2*a)))
    (rows : ∀ d : ℕ, 1 ≤ d → d ≤ k → w^2 * amMass n a ≤
      ((d:ℝ)*(1-2*a))^2 * ahQ n (ahL n d a (2*a)))
    (tail : ∑ i ∈ Icc (k+1) (n-1), afJ a i / (i:ℝ)^2 ≤ h)
    (win : (1+h)*w^2 < b^2+x*(f^2-w^2)+y*(g^2-w^2)) : 1 < nScore a n := by
  have u := amMassPos hn ap
  have bd := asmCredit hn ap au lead first
  have fr := awlBlock hn ap au lead (by decide : 1 ≤ 2) j.1 fg front
  have nx := awlBlock hn ap au lead (by decide : 1 ≤ 4) j.2 gg nexts
  have mid : 0 ≤ ∑ i ∈ Icc 8 k, ahMult n a * afPart (n-1) a i := by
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
  have blocks : Icc 2 k = Icc 2 3 ∪ Icc 4 7 ∪ Icc 8 k := by
    ext i
    simp only [mem_Icc,mem_union]
    omega
  have ds : Disjoint (Icc 2 3 ∪ Icc 4 7) (Icc 8 k) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_union,mem_Icc] at hi hj
    omega
  have dt : Disjoint (Icc (2:ℕ) 3) (Icc 4 7) := by decide
  rw [afPositiveIff ap hn]
  apply pos_of_mul_pos_right _ (show 0 ≤ ahMult n a by unfold ahMult; positivity)
  rw [mul_sum,eq,sum_insert (by simp; omega),sum_union dis,blocks,sum_union ds,sum_union dt]
  linarith only [bd,fr,nx,mid,z,mul_lt_mul_of_pos_right win u,
    mul_le_mul_of_nonneg_right tail (mul_nonneg (sq_nonneg w) u.le)]


#print axioms awlScore

end Pairing.Work.Growth
