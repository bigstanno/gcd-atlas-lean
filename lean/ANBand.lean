import ANSquare
import ANRate
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

def anFee (n d : ℕ) (a : ℝ) :=
  ((∑ e ∈ n.divisors, anRate e a)+(1-2*a))*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)

def anRows (n d : ℕ) (a : ℝ) : Prop :=
  ∀ j : ℕ, (n:ℝ)*ahB n a - anFee n d a ≤ (d:ℝ)*(1-2*a) *
    (∑ i ∈ range (n-1), if i=j then (0:ℝ) else ahL n d a (2*a) i)

variable {u v w z : ℝ} {m : ℕ}

theorem anBand (hd : 1 ≤ d) (large : 40000*d ≤ n)
    (row : anRows n d a) (rates : (∑ e ∈ n.divisors, anRate e a) ≤ 17/3)
    (base : 6/5 ≤ ahB n a)
    (up : 0 < u) (lo : u ≤ a) (ru : v ≤ 1) (wp : 0 ≤ w) (wu : w ≤ 1)
    (slope : 1-2*u ≤ v*(1-u)^2) (gap : v^2 ≤ (999/1000)*w^2)
    (mp : 0 < m) (rr : 0 < r) (ht : (m:ℝ)/r ≤ 1-2*a)
    (zp : 0 < z) (zk : z^r ≤ (40000:ℝ)^m)
    (win : 17/3+(1-2*u) < (1-w)*(6/5)*z) :
    0 < afPart (n-1) a d := by
  have hn : 4 ≤ n := by omega
  have ap := up.trans_le lo
  have au : 2*a < 1 := by linarith only [ht,show 0 < (m:ℝ)/r by positivity]
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have big : (40000:ℝ) ≤ (n:ℝ)/d := by
    rw [le_div_iff₀ dp]
    exact_mod_cast large
  have power := amRoot (show (1:ℝ) ≤ (n:ℝ)/d by linarith only [big]) zp.le m r rr
    (zk.trans (pow_le_pow_left₀ (by norm_num) big m)) ht
  have fac : (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)*((n:ℝ)/d)^(1-2*a) = n := by
    rw [mul_assoc,← Real.mul_rpow dp.le (by positivity),mul_div_cancel₀ _ dp.ne',
        ← Real.rpow_add np,show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
  have out : anFee n d a < (1-w)*(6/5)*(n:ℝ) := by
    have h : ((∑ e ∈ n.divisors, anRate e a)+(1-2*a)) < (1-w)*(6/5)*((n:ℝ)/d)^(1-2*a) :=
      lt_of_lt_of_le (by linarith only [win,lo,rates])
        (mul_le_mul_of_nonneg_left power (mul_nonneg (sub_nonneg.mpr wu) (by norm_num)))
    unfold anFee
    rw [mul_assoc]
    refine (mul_lt_mul_of_pos_right h (by positivity : 0 < (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a))).trans_eq ?_
    rw [mul_assoc ((1-w)*(6/5)),mul_comm (((n:ℝ)/d)^(1-2*a)),fac]
  have short := out.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left base (sub_nonneg.mpr wu)) np.le)
  refine anPositive (w:=w) hn hd ap au wp
    (amGap (by omega) au up.le lo ru (by linarith [sq_nonneg w]) slope
      (by linarith only [gap])) row ?_
  linarith only [short]

#print axioms anBand
end Pairing.Work.Growth
