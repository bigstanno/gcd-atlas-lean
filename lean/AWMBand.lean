import AVLHarm
import AVLLead
import AVLBase
import ASDRate
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2400000
variable {n q : ℕ} {a b B F l z : ℝ}

/-- Rational endpoint certificates for the row loss and for the lead. -/
theorem awmBand (sz : 500000 ≤ n) (up : n ≤ 5000000)
    (ha : 0 < a) (hi : a ≤ 1/4) (lo : l ≤ a) (lp : 0 ≤ l)
    (rates : (∑ e ∈ n.divisors, anRate e a)+(1-2*a) ≤ b) (bp : 0 ≤ b)
    (base : B ≤ ahB n a) (Bp : 0 < B)
    (j u k : ℕ) (jp : 1 ≤ j) (cap : 2*a ≤ 1/(j:ℝ))
    (test : u^j*2 ≤ 1000^j) (fp : 0 ≤ F)
    (budget : 1+16+(j:ℝ)*k*(7/10) ≤ F * (1+(j:ℝ)*((u:ℝ)/1000 - 1/2^k)))
    (r s : ℕ) (sp : 0 < s) (root : (r:ℝ)/s ≤ 1-2*a)
    (zp : 0 < z) (rad : z^s ≤ (500000:ℝ)^r)
    (gap : (2*b*F/B/z+1/49000)*(1-l)^4 ≤ (2*((r:ℝ)/s))*l^2) :
    1 < nScore a n := by
  have hn : 4 ≤ n := by omega
  have fees := avlHarmonic hn up ha j jp cap u 1000 k test (by decide) fp
    (by push_cast; exact budget)
  apply avlCost hn ha (by linarith) rates bp fees fp
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pow : z ≤ (n:ℝ)^(1-2*a) := amRoot (by exact_mod_cast (show 1 ≤ n by omega))
    zp.le r s sp (rad.trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast sz) r)) root
  have ll : 0 ≤ 2*b*F/B := by positivity
  have error : (n:ℝ)^(2*a)*(2*b*F/B)/n ≤ 2*b*F/B/z := by
    rw [div_le_div_iff₀ np zp,mul_right_comm]
    have eq : (n:ℝ)^(2*a)*(n:ℝ)^(1-2*a) = n := by
      rw [← Real.rpow_add np,show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
    have h := (mul_le_mul_of_nonneg_left pow (by positivity : 0 ≤ (n:ℝ)^(2*a))).trans_eq eq
    exact (mul_le_mul_of_nonneg_right h ll).trans_eq (mul_comm _ _)
  have g : (2*b*F/B/z+1/49000)*(1-a)^4 ≤ (2-4*a)*a^2 := by
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ 1-a) (sub_le_sub_left lo 1) 4)
      (by positivity : 0 ≤ 2*b*F/B/z+1/49000)).trans (gap.trans (mul_le_mul
        (by linarith only [root]) (pow_le_pow_left₀ lp lo 2) (sq_nonneg _) (by linarith)))
  have v := avlLead (by omega : 150000 ≤ n) ha hi base (by positivity) ll error g
  rw [div_mul_cancel₀ _ Bp.ne'] at v
  unfold aqErr
  linarith only [v]

theorem awmRate {p : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (ha : 0 < a) (hi : a ≤ 1/4) :
    (∑ e ∈ (2*(p*q)).divisors, anRate e a)+(1-2*a) ≤ 31/5 := by
  have t : (2:ℝ)^(2*a) ≤ 10/7 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2*a ≤ 1/2 by linarith)).trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have r := asdRateSum (R:=3/10) hp hq pg le ha (by linarith only [t])
  linarith only [ha,r]

#print axioms awmRate
#print axioms awmBand
end Pairing.Work.Growth
