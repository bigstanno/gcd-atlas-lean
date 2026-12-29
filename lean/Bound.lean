import Moments
namespace Shift
noncomputable section
set_option maxHeartbeats 2200000
variable {P S R V B X Y U m E F K q a : ℝ}
structure Inputs (P S R V B X Y U m E F K : ℝ) : Prop where
  big : 128≤P
  rows : P^4≤6.25*m
  k : 5.94≤K
  ku : K≤5.95
  s : 18.2≤S
  su : S≤18.4
  edge : 1/16≤E
  mean : 0≤m*(E-F) ∧ m*(E-F)≤0.19
  mass : 4≤X
  anchor : 0≤P^6*(X-U) ∧ P^6*(X-U)≤25000
  extra : 0≤P^8*(Y-U) ∧ P^8*(Y-U)≤20000000
  tail : 0≤P^4*B-P*(257/48) ∧ P^4*B-P*(257/48)≤17
  rest : 0≤P^4*R ∧ P^4*R≤1
  pairs : 0≤V ∧ V≤105

theorem bound (h : Inputs P S R V B X Y U m E F K)
    (eq : a = K*(Y/X)/(F/E*column P S B R V)*((P*q-1)/P^4)) :
    (D S/K-2/P < shift P (Y/X) (column P S B R V) (F/E) K ∧
     shift P (Y/X) (column P S B R V) (F/E) K < D S/K+3/P) ∧
    (P^3/K-q ≤ 0.048-2/P → 1<a) ∧
    (0.050+3/P ≤ P^3/K-q → a<1) := by
  obtain ⟨dl,du,hz,zp,zu⟩ := columnError h.big h.s h.su h.tail h.rest h.pairs
  have hx := triangleError h.big h.mass h.anchor h.extra
  have he := meanError h.big h.rows h.edge h.mean
  exact ⟨central h.big h.k (by linarith) (by linarith) hx hz he zp.le zu,
    sides h.big h.k h.ku dl du hx hz he zp zu eq⟩

theorem magnitude (h : Inputs P S R V B X Y U m E F K)
    (eq : a = K*(Y/X)/(F/E*column P S B R V)*((P*q-1)/P^4))
    (N : ℝ) (t : P^3/K=q+N) :
    a-1 = (shift P (Y/X) (column P S B R V) (F/E) K-N) /
      (q+N-shift P (Y/X) (column P S B R V) (F/E) K-1/P) := by
  have H := h.big
  have pp : 0<P := by linarith
  have kp : 0<K := by linarith [h.k]
  have ep : 0<E := by linarith [h.edge]
  have xp : 0<X := by linarith [h.mass]
  have bg : 1000<P^4 := by nlinarith [pow_le_pow_left₀ (by norm_num) H 4]
  have xe := triangleError h.big h.mass h.anchor h.extra
  have ee := meanError h.big h.rows h.edge h.mean
  have yp : 0<Y/X := pos_of_mul_pos_right (by linarith [(abs_le.mp xe).1] : 0<P^4*(Y/X)) (by positivity)
  have fp : 0<F/E := pos_of_mul_pos_right (by linarith [ee.2] : 0<P^4*(F/E)) (by positivity)
  have zp := (columnError h.big h.s h.su h.tail h.rest h.pairs).2.2.2.1
  generalize column P S B R V = z at *
  generalize Y/X = x at *
  generalize F/E = e at *
  have dn : q+N-shift P x z e K-1/P = P^3/K*(e*z/x) := by
    rw [← t,shift];ring
  rw [dn,eq,shift,show N=P^3/K-q by linarith]
  field_simp
  ring
#print axioms bound
#print axioms magnitude
end
end Shift
