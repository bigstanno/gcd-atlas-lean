import ASBase
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2100000
variable {n m p q : ℕ}
theorem asXBound (hm : 17 ≤ m) :
    aeAvg (acPairs m) (fun k => Real.exp (aeX k / 8)) ≤ 41/16 := by
  have h : 2 ≤ m := by omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have t : (∑ i : Fin m, Real.exp ((abLog m - abLog i) / 2))/(m:ℝ) ≤ 17/8 := by
    rw [div_le_iff₀ mp]
    have t := aeTMoment m (c:=1/2) (by norm_num) (by norm_num)
    simp_rw [show ∀ x : ℝ, 1/2*x = x/2 by intro x; ring] at t
    linarith only [t,show (17:ℝ) ≤ m by exact_mod_cast hm]
  have g := (div_le_iff₀ (aePop h)).mpr (aeGcd h)
  refine (aeMono (s:=acPairs m) (fun k _ => aeJX k)).trans ?_
  simp only [aeAdd,aeScale]
  rw [aeLeft h (fun i : Fin m => Real.exp (aeT m i/2)),
    aeRight h (fun i : Fin m => Real.exp (aeT m i/2)),
    aeTotal (m:=m) (fun i j => Real.exp (abG i j /2))]
  unfold aeT
  linarith only [t,g]

theorem asYIdentity (hn : 4 ≤ n) (a : ℝ) :
    aeAvg (acPairs (n-1)) (fun i => Real.exp (a * aeY i)) = ahV n a := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have b : abLog (n-1) = Real.log n := by
    unfold abLog
    rw [Nat.sub_add_cancel (by omega)]
  have eq : Real.exp (a*(4*abLog (n-1))) = ((n:ℝ)^a)^4 := by
    rw [b,Real.rpow_def_of_pos np,← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have y : (fun i : Fin (n-1) × Fin (n-1) => Real.exp (a * aeY i)) =
      (fun i => Real.exp (a*(4*abLog (n-1))) * aeV a i) := by
    funext k
    rw [aeY,mul_add,Real.exp_add,mul_add,Real.exp_add,aeKernelExp,aeKernelExp,mul_comm]; rfl
  rw [y,aeScale,eq,ahVscale hn]

theorem asYBound {b M : ℝ} (hn : 4 ≤ n)
    (cap : ahB n (1/8) ≤ b) (check : ((n:ℝ)*b)^2 ≤ (1-1/8)^2*(M*ahPop n)) :
    aeAvg (acPairs (n-1)) (fun i => Real.exp (aeY i / 8)) ≤ M := by
  simp_rw [show ∀ i : Fin (n-1) × Fin (n-1), aeY i/8 = 1/8*aeY i by intro i; ring]
  rw [asYIdentity hn, ahV,div_le_iff₀ (ahPopPos hn)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<(1-1/8)^2)
  have one := ahBOne hn (by norm_num : (0:ℝ)<1/8)
  refine (ahVHi hn (by norm_num) (by norm_num)).trans ?_
  exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (by linarith only [one]))
    (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg n)) 2).trans check

#print axioms asXBound
#print axioms asYIdentity
#print axioms asYBound
end Pairing.Work.Growth
