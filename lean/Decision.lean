import Sandwich
namespace Shift
noncomputable section
set_option maxHeartbeats 2000000
variable {x z e P D K q a : ℝ}
lemma compare (pp : 0<P) (kp : 0<K) (xp : 0<x) (ep : 0<e) (zp : 0<z)
    (eq : a = K*x/(e*z)*((P*q-1)/P^4)) :
    (1<a ↔ 0 < q-P^3/K + shift P x z e K) ∧
    (a<1 ↔ q-P^3/K + shift P x z e K < 0) := by
  have id : a-1 = (K*x/(e*z*P^3))*(q-P^3/K + shift P x z e K) := by
    rw [eq,shift];field_simp;ring
  have k : 0 < K*x/(e*z*P^3) := by positivity
  rw [← sub_pos (a:=a) (b:=1),← sub_neg (a:=a) (b:=1),id,mul_pos_iff_of_pos_left k]
  simp only [true_and]
  simpa only [mul_zero] using (show _ ↔ q-P^3/K + shift P x z e K < 0 from mul_lt_mul_iff_right₀ k)
theorem sides (hP : 128≤P) (hk : 5.94 ≤ K) (ku : K≤5.95)
    (hd : 0.29≤D) (du : D≤0.295)
    (hx : |P^4*(x-1)| ≤ 1)
    (hz : -3 ≤ P^4*(1-z)-P*D ∧ P^4*(1-z)-P*D ≤ 1)
    (he : 0 ≤ P^4*(1-e) ∧ P^4*(1-e) ≤ 20)
    (zp : 0<z) (zu : z≤1)
    (eq : a = K*x/(e*z)*((P*q-1)/P^4)) :
    (P^3/K-q ≤ 0.048-2/P → 1<a) ∧
    (0.050+3/P ≤ P^3/K-q → a<1) := by
  have pp : 0<P := by linarith
  have kp : 0<K := by linarith
  have big : 1000 < P^4 := by nlinarith [show 128^4 ≤ P^4 from pow_le_pow_left₀ (by norm_num) hP 4]
  have xp : 0<x := pos_of_mul_pos_right (by linarith [(abs_le.mp hx).1] : 0<P^4*x) (by positivity)
  have ep : 0<e := pos_of_mul_pos_right (by linarith [he.2] : 0<P^4*e) (by positivity)
  have t := central hP hk (by linarith : 0≤D) (by linarith) hx hz he zp.le zu
  have r := compare pp kp xp ep zp eq
  have u : D/K<0.050 := (div_lt_iff₀ kp).mpr (by linarith)
  have l : 0.048<D/K := (lt_div_iff₀ kp).mpr (by linarith)
  exact ⟨fun h => r.1.mpr (by linarith [t.1]),fun h => r.2.mpr (by linarith [t.2])⟩
#print axioms sides
end
end Shift
