import Decision
namespace Shift
noncomputable section
set_option maxHeartbeats 2800000
variable {P S R V B X Y U m E F : ℝ}

lemma meanError (h : 128≤P) (m1 : P^4≤6.25*m) (ep : 1/16≤E)
    (d : 0≤m*(E-F) ∧ m*(E-F)≤0.19) :
    0≤P^4*(1-F/E) ∧ P^4*(1-F/E)≤20 := by
  have e : 0<E := by linarith
  have pp : 0<P := by linarith
  have mp : 0<m := by linarith [show 0<P^4 by positivity]
  have diff : 0≤E-F := nonneg_of_mul_nonneg_right d.1 mp
  rw [show 1-F/E=(E-F)/E by field_simp,← mul_div_assoc]
  constructor
  · exact div_nonneg (by positivity) e.le
  rw [div_le_iff₀ e]
  linarith [mul_le_mul_of_nonneg_right m1 diff,d.2]

lemma triangleError (h : 128≤P) (low : 4≤X)
    (a : 0≤P^6*(X-U) ∧ P^6*(X-U)≤25000)
    (b : 0≤P^8*(Y-U) ∧ P^8*(Y-U)≤20000000) :
    |P^4*(Y/X-1)|≤1 := by
  have xp : 0<X := by linarith
  have pp : 0<P := by linarith
  have v : P^4*(X-U)≤2 := by
    apply (mul_le_mul_iff_right₀ (show 0<P^2 by positivity)).mp
    nlinarith only [a.2,pow_le_pow_left₀ (by norm_num) h 2]
  have w : P^4*(Y-U)≤2 := by
    apply (mul_le_mul_iff_right₀ (show 0<P^4 by positivity)).mp
    nlinarith only [b.2,pow_le_pow_left₀ (by norm_num) h 4]
  have f := nonneg_of_mul_nonneg_right a.1 (by positivity : 0<P^6)
  have g := nonneg_of_mul_nonneg_right b.1 (by positivity : 0<P^8)
  rw [abs_le]
  constructor <;> field_simp <;>
    linarith [mul_nonneg (by positivity : 0≤P^4) f,mul_nonneg (by positivity : 0≤P^4) g]

def D (S : ℝ) := (257/48)/S
def column (P S B R V : ℝ) := (2*(S-B-1/P^4+R)+V/P^4)/(2*S)
lemma columnError (h : 128≤P) (s : 18.2≤S) (su : S≤18.4)
    (tail : 0≤P^4*B-P*(257/48) ∧ P^4*B-P*(257/48)≤17)
    (r : 0≤P^4*R ∧ P^4*R≤1)
    (v : 0≤V ∧ V≤105) :
    0.29 ≤ D S ∧ D S ≤ 0.295 ∧
    (-3 ≤ P^4*(1-column P S B R V)-P*D S ∧ P^4*(1-column P S B R V)-P*D S ≤ 1) ∧
    0<column P S B R V ∧ column P S B R V ≤ 1 := by
  have sp : 0<S := by linarith
  have pp : 0<P := by linarith
  have dl : 0.29 ≤ D S := (le_div_iff₀ sp).mpr (by linarith)
  have du : D S ≤ 0.295 := (div_le_iff₀ sp).mpr (by linarith)
  have t : -3 ≤ P^4*(1-column P S B R V)-P*D S ∧ P^4*(1-column P S B R V)-P*D S ≤ 1 := by
    unfold column D
    constructor <;> field_simp <;> linarith [tail.1,tail.2,r.1,r.2,v.1,v.2]
  have high : P+1<P^4 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1≤P) (show 2≤4 by decide)]
  refine ⟨dl,du,t,?_,?_⟩
  · apply pos_of_mul_pos_right _ (show 0<P^4 by positivity).le
    linarith [t.2,mul_le_mul_of_nonneg_left du pp.le]
  apply (mul_le_mul_iff_right₀ (show 0<P^4 by positivity)).mp
  linarith [t.1,mul_le_mul_of_nonneg_left dl pp.le]
#print axioms columnError
#print axioms triangleError
#print axioms meanError
end
end Shift
