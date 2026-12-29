import AFQMass
import AFPrefix

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1400000

def afCostBoundQ (p : ℕ) : ℝ := (5*(p:ℝ)-1)/8
def afR (p : ℕ) (a : ℝ) : ℝ := (((2*(p:ℝ)*afCostBoundQ p)^2)⁻¹)^a

private theorem afBp {p : ℕ} (pg : 3 ≤ p) : 0 < afCostBoundQ p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast pg
  unfold afCostBoundQ
  linarith

theorem afRPos (p : ℕ) (pg : 3 ≤ p) (a : ℝ) (ha : 0 < a) :
    0 < afR p a * (a / afCostBoundQ p) := by
  have b := afBp pg
  have pp : 0 < p := by omega
  unfold afR
  positivity

private theorem afCp (p i : ℕ) : 0 < afCost p i := by
  have h := Nat.gcd_pos_of_pos_left (2*p) (Nat.succ_pos i)
  unfold afCost
  positivity

private theorem afLabel {i q : ℕ} (hq : 0 < q) (hd : q ∣ i+1) :
    i+1 = q*(i/q + 1) := by
  obtain ⟨s,hs⟩ := hd
  have sp : 0 < s := by
    by_contra! h
    have sz : s = 0 := by omega
    simp [sz] at hs
  have quo : i/q = s-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm, Nat.mul_sub, mul_one]
      omega
    · rw [Nat.sub_add_cancel sp, mul_comm]
      omega
  rw [quo, Nat.sub_add_cancel sp, hs]

/-- Restricting to q-multiples cancels q from both arguments of the kernel. -/
private theorem afQLeg {p q i m : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hm : m+1 = q*(2*p)) (hd : q ∣ i+1) :
    Arrival.kernel 1 i m = (2*(p:ℝ)*afCost p (i/q))⁻¹ := by
  have hi := afLabel hq hd
  have hi' : Arrival.size i = (q:ℝ) * (((i/q : ℕ):ℝ) + 1) := by
    unfold Arrival.size
    exact_mod_cast hi
  have hm' : Arrival.size m = (q:ℝ) * (2*(p:ℝ)) := by
    unfold Arrival.size
    exact_mod_cast hm
  have gp := Nat.gcd_pos_of_pos_left (2*p) (Nat.succ_pos (i/q))
  rw [Study03.kernelValue, hi', hm', hi, hm, Nat.gcd_mul_left, Nat.cast_mul, afCost]
  field_simp

/-- The affine tangent to the two-variable inverse power at x = y = b. -/
private theorem afTangent {a b c x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    let r := (((c*b)^2)⁻¹)^a
    r * (a/b) * ((b-x)+(b-y)) ≤ ((c*x)⁻¹)^a * ((c*y)⁻¹)^a - r := by
  intro r
  let t := -(Real.log (x/b) + Real.log (y/b))*a
  have eq : ((c*x)⁻¹)^a * ((c*y)⁻¹)^a = r * Real.exp t := by
    unfold r t
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add,
      Real.log_inv, Real.log_inv, Real.log_inv, Real.log_pow,
      Real.log_div hx.ne' hb.ne', Real.log_div hy.ne' hb.ne',
      Real.log_mul hc.ne' hx.ne', Real.log_mul hc.ne' hy.ne', Real.log_mul hc.ne' hb.ne']
    push_cast
    congr 1
    ring
  have lo : a/b * ((b-x)+(b-y)) ≤ t := by
    have h := add_le_add (Real.log_le_sub_one_of_pos (div_pos hx hb))
      (Real.log_le_sub_one_of_pos (div_pos hy hb))
    rw [show a/b * ((b-x)+(b-y)) = -((x/b-1)+(y/b-1))*a by field_simp; ring]
    exact mul_le_mul_of_nonneg_right (neg_le_neg h) ha.le
  have hr : 0 < r := by unfold r; positivity
  rw [eq, mul_assoc, ← mul_sub_one]
  apply mul_le_mul_of_nonneg_left _ hr.le
  linarith only [lo, Real.add_one_le_exp t]

private theorem afQStrictMean {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) {a : ℝ} (ha : 0 < a) (ua : a ≤ 1) :
    let m := 2*(p*q)-1
    aeAvg (acPairs m) (aeV a) < afR p a := by
  intro m
  have pq : 9 ≤ p*q := Nat.mul_le_mul pg (pg.trans le)
  have hm : 2 ≤ m := by unfold m; omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have cp : 0 < 2*(p:ℝ)*afCostBoundQ p :=
    mul_pos (by have := hp.pos; positivity) (afBp pg)
  let x := (∑ i : Fin m, Arrival.kernel 1 i m) / (m:ℝ)
  have xp : 0 ≤ x :=
    div_nonneg (sum_nonneg fun i _ => (Study03.kn i m).le) mp.le
  have bound : x < (2*(p:ℝ)*afCostBoundQ p)⁻¹ := by
    unfold x
    rw [div_lt_iff₀ mp, ← div_eq_inv_mul, lt_div_iff₀ cp]
    exact afQMass hp hq pg le
  refine lt_of_le_of_lt (afMean hm ha ua) ?_
  rw [afR, ← inv_pow]
  exact Real.rpow_lt_rpow (sq_nonneg _)
    (sq_lt_sq' (lt_of_lt_of_le (neg_lt_zero.mpr (inv_pos.mpr cp)) xp) bound) ha

/-- A strict lower bound for centered incident products on the q-multiples.
Strictness comes from the mean, even at the point of tangency. -/
theorem afQTangent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {a : ℝ} (ha : 0 < a) (ua : a ≤ 1) :
    let m := 2*(p*q)-1
    ∀ k : Fin m × Fin m, q ∣ k.1.val+1 → q ∣ k.2.val+1 →
      afR p a * (a / afCostBoundQ p) *
        ((afCostBoundQ p - afCost p (k.1.val / q)) + (afCostBoundQ p - afCost p (k.2.val / q))) <
      aeV a k - aeAvg (acPairs m) (aeV a) := by
  intro m k h₁ h₂
  have pq : 9 ≤ p*q := Nat.mul_le_mul pg (pg.trans le)
  have hm : m+1 = q*(2*p) := by
    unfold m
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*(p*q))]
    ring
  refine lt_of_le_of_lt ?_ (sub_lt_sub_left (afQStrictMean hp hq pg le ha ua) (aeV a k))
  rw [aeV, Halves.power a, Halves.power a, afQLeg hp.pos hq.pos hm h₁, afQLeg hp.pos hq.pos hm h₂]
  exact afTangent ha (afBp pg) (show 0 < 2*(p:ℝ) by have := hp.pos; positivity)
    (afCp p (k.1.val/q)) (afCp p (k.2.val/q))

#print axioms afRPos
#print axioms afQTangent
end Pairing.Work.Growth
