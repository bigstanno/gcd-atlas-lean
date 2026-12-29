import AVMBand
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q d k : ℕ} {a : ℝ}

variable {b B R x : ℝ}

/-- Matching the weight of asdMix to the target b cancels ahB n exactly.
The same rate bound holds for repeated primes. -/
theorem awlRow (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (hn : 4 ≤ 2*(p*q)) (ha : 0 < a) (au : 2*a < 1)
    (hd : 1 ≤ d) (base : B ≤ ahB 2 a)
    (rt : (1-R)*(2:ℝ)^(2*a) ≤ 1)
    (bl : 0 ≤ b) (bu : b ≤ 1) (bp : 0 ≤ B)
    (root : x ≤ ((↑(2*(p*q):ℕ):ℝ)/d)^(1-2*a))
    (win : (1+3*b)*(1+R)+(1-2*a) ≤ (1-b)*B*x) :
    let n := 2*(p*q)
    b^2*amMass n a ≤ ((d:ℝ)*(1-2*a))^2 * ahQ n (ahL n d a (2*a)) := by
  intro n
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by unfold n; omega)
  have sp := sub_nonneg.mpr bu
  have fac : (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)*((n:ℝ)/d)^(1-2*a) = n := by
    rw [mul_assoc,← Real.mul_rpow dp.le (by positivity),mul_div_cancel₀ _ dp.ne',
        ← Real.rpow_add np,show 2*a+(1-2*a)=1 by ring,Real.rpow_one]
  have fee : ((1+3*b)*(1+R)+(1-2*a))*((n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)) ≤
      (1-b)*ahB 2 a*(n:ℝ) := by
    have h : (1+3*b)*(1+R)+(1-2*a) ≤ (1-b)*B*((n:ℝ)/d)^(1-2*a) :=
      win.trans (mul_le_mul_of_nonneg_left root (mul_nonneg sp bp))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left base sp) np.le)
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^(2*a)*(d:ℝ)^(1-2*a))).trans_eq ?_
    rw [mul_assoc ((1-b)*B),mul_comm (((n:ℝ)/d)^(1-2*a)),fac]
  have pn : 0 ≤ ahB n a := zero_le_one.trans (ahBOne hn ha)
  rw [amMass,← mul_pow,← max_eq_left (show 0 ≤ b*((n:ℝ)*ahB n a) by positivity)]
  have tp : 0 ≤ (d:ℝ)*(1-2*a) := mul_nonneg dp.le (by linarith)
  refine anSquared ?_ tp ?_
  · intro i
    unfold ahL ahPower
    split <;> positivity
  intro j
  have row := asdMix hn hd (dvd_mul_right 2 (p*q)) ha au bl bu
    (asdRateSum hp hq pg le ha rt) (asdRatePair ha rt) j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (n-1)) (fun i _ =>
    show (if i=j then (0:ℝ) else aoThin n d a i) ≤
      (if i=j then (0:ℝ) else ahL n d a (2*a) i) by
        split
        · exact le_rfl
        · exact (aoThinPoint hd ha i).1)) tp)
  unfold n at *
  linarith only [row,fee]

theorem awlPair {l : ℝ} (ap : 0 < a) (ll : l ≤ (2:ℝ)^(2*a))
    (be : B ≤ (1+l)/2) : B ≤ ahB 2 a := by
  unfold ahB
  rw [Nat.prime_two.divisors,sum_insert (by decide),sum_singleton,
    avmJOne ap,avmJPrime Nat.prime_two ap]
  push_cast
  linarith only [ll,be]

#print axioms awlRow
#print axioms awlPair

end Pairing.Work.Growth
