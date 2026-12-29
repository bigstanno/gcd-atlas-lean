import AWULeg
import AWUEdge
import ATUpper
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

/-- The weighted Jordan sum avoids the loss in replacing every local rate by one. -/
private theorem awuLeftCompare {C : ℝ} (sz : 500000 ≤ n) (ha : 0 < a) (hi : 2*a < 1)
    (cp : 0 ≤ C)
    (fee : ahA (Icc 1 (n-1)) a * (ahB n a)^2 <
      C*(999/1000)*(1-a)^4*(n:ℝ)^(3*a-1)) :
    atNull n a < C*(n:ℝ)^(1-3*a) := by
  have hn : 4 ≤ n := by omega
  have big : (500000:ℝ) ≤ n := by exact_mod_cast sz
  have np : 0 < (n:ℝ) := by linarith
  have pop : 999/1000 * (n:ℝ)^2 ≤ ahPop n := by
    unfold ahPop
    nlinarith [mul_nonneg np.le (show 0 ≤ (n:ℝ)-3000 by linarith)]
  have e : ((n:ℝ)^a)^6 * (n:ℝ)^(1-3*a) = (n:ℝ)^2*(n:ℝ)^(3*a-1) := by
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np,
      show a*↑(6:ℕ)+(1-3*a) = 2+(3*a-1) by push_cast;ring,Real.rpow_add np,Real.rpow_two]
  have t := mul_le_mul_of_nonneg_left pop
    (show 0 ≤ C*(1-a)^4*((n:ℝ)^2*(n:ℝ)^(3*a-1)) by positivity)
  have pp := ahPopPos hn
  have pos : 0 < 1-a := by linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((n:ℝ)^a)^6 * ((1-a)^4 * ahPop n) by positivity)
  rw [mul_right_comm _ _ (atNull n a),mul_right_comm _ _ (C*_)]
  change ((n:ℝ)^a)^6 * ajNull n a * ((1-a)^4 * ahPop n) < _
  refine (ajNullBound hn ha hi).trans_lt ?_
  rw [mul_left_comm _ C,e]
  refine lt_of_lt_of_le ?_ (t.trans_eq (by ring))
  linarith only [mul_lt_mul_of_pos_left fee (pow_pos np 4)]

theorem awuLeft (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (sz : 500000 ≤ 2*(p*q)) (qbig : 1582 ≤ q) :
    let n := 2*(p*q)
    atNull n (3/8) < atnFactor p*(n:ℝ)^(1-3*(3/8:ℝ)) := by
  intro n
  have size : 500000 ≤ n := sz
  have hn : 4 ≤ n := by omega
  have big : (500000:ℝ) ≤ n := by exact_mod_cast size
  have rt : 103/20 ≤ (n:ℝ)^(3*(3/8:ℝ)-1) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 103/20)
      (by positivity : 0 ≤ (n:ℝ)^(3*(3/8:ℝ)-1)) (by decide : (8:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show (3*(3/8:ℝ)-1)*(↑(8:ℕ):ℝ)=1 by norm_num, Real.rpow_one]
    exact le_trans (by norm_num) big
  have edge := awuEdge hn (by unfold n; omega)
  have bp := zero_le_one.trans (ahBOne hn (by norm_num : (0:ℝ)<3/8))
  refine awuLeftCompare size (by norm_num) (by norm_num) (atnFactorPos p) ?_
  refine (mul_le_mul_of_nonneg_right edge (sq_nonneg _)).trans_lt ?_
  unfold atnFactor
  split
  · have b : ahB n (3/8) ≤ 187/100 := awuLegBig hp hq pg le sz qbig (by assumption)
    linarith only [rt,pow_le_pow_left₀ bp b 2]
  · have b : ahB n (3/8) ≤ 218/100 := awuLegSmall hp hq pg le sz qbig
    linarith only [rt,pow_le_pow_left₀ bp b 2]

#print axioms awuLeft

end Pairing.Work.Growth
