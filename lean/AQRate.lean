import APEarlyWins
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {c : ℝ}

theorem aqRate (hn : 4 ≤ n) (ha : 0 < a) :
    (∑ e ∈ n.divisors, anRate e a) ≤ (n:ℝ)^(2*a) := by
  refine le_trans ?_ (afJSum ha (show 0 < n by omega)).le
  refine sum_le_sum fun e he => ?_
  have ep := Nat.pos_of_mem_divisors he
  exact div_le_self (afJPos ha ep).le
    (Real.one_le_rpow (by exact_mod_cast ep) (by positivity))

theorem aqPower (hn : 4 ≤ n) (up : n ≤ 10^9) (j : ℕ)
    (jp : 0 < j) (cp : 0 ≤ c) (big : (10:ℝ)^9 ≤ c^j)
    (exp : 2*a ≤ 1/(j:ℝ)) : (n:ℝ)^(2*a) ≤ c := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine (Real.rpow_le_rpow_of_exponent_le np exp).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) cp jp.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
    one_div_mul_cancel (show (j:ℝ) ≠ 0 by positivity),Real.rpow_one]
  exact le_trans (by exact_mod_cast up) big

#print axioms aqRate
#print axioms aqPower
end Pairing.Work.Growth
