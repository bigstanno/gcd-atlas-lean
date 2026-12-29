import ZTriangle

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2200000

private theorem zRatio {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (d : a ∣ b) :
    Arrival.kernel 1 (a-1) (b-1) = (a:ℝ) / b := by
  have ca : ((a-1:ℕ):ℝ) + 1 = a := by
    exact_mod_cast Nat.sub_add_cancel ha
  have cb : ((b-1:ℕ):ℝ) + 1 = b := by
    exact_mod_cast Nat.sub_add_cancel hb
  simp only [Arrival.kernel, Atlas.powN, Arrival.geom, mul_one, Real.rpow_neg_one,
    Real.rpow_two, ca,cb,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,Nat.gcd_eq_left d]
  field_simp

/-- The old labels q and pq lie strictly below 2pq and attain the bound. -/
theorem zTriangleSharp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q-1 < p*q-1 ∧ p*q-1 < 2*(p*q)-1 ∧
    Arrival.kernel 1 (q-1) (p*q-1) *
      (Arrival.kernel 1 (q-1) (2*(p*q)-1) *
        Arrival.kernel 1 (p*q-1) (2*(p*q)-1)) =
        1/(4*(p:ℝ)^2) := by
  have pp := hp.pos
  have pq := hq.pos
  have pm : 0 < p*q := Nat.mul_pos pp pq
  have pn : 0 < 2*(p*q) := by omega
  have step : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pq
  refine ⟨by omega,by omega,?_⟩
  have d : q ∣ p*q := dvd_mul_left q p
  have e : p*q ∣ 2*(p*q) := dvd_mul_left (p*q) 2
  rw [zRatio pq pm d, zRatio pq pn (d.trans e), zRatio pm pn e]
  push_cast
  field_simp
  ring

#print axioms zTriangle
#print axioms zTriangleSharp
end Pairing.Work.Growth
