import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000

/-- Zeroth, first and second moments of a finite exponential sum.
Keeping the two inequalities before division allows vanishing summands. -/
def PEnvelope (M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ g h : ℝ → ℝ, ∀ x, HasDerivAt f (g x) x ∧ HasDerivAt g (h x) x ∧
    |g x| ≤ M * f x ∧ 0 ≤ h x ∧ h x ≤ M^2 * f x

variable {M b : ℝ} {f : ℝ → ℝ}

theorem pEnvZero (M : ℝ) : PEnvelope M (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, fun x => ⟨hasDerivAt_const x _,hasDerivAt_const x _,?_⟩⟩
  simp

theorem pEnvExp (hb : |b| ≤ M) : PEnvelope M (fun x => Real.exp (b*x)) := by
  refine ⟨fun x => Real.exp (b*x)*b,fun x => Real.exp (b*x)*b*b,?_⟩
  intro x
  have hd : HasDerivAt (fun y => Real.exp (b*y)) (Real.exp (b*x)*b) x := by
    simpa using ((hasDerivAt_id' x).const_mul b).exp
  refine ⟨hd,hd.mul_const _,?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  · dsimp only
    rw [mul_assoc,← sq]
    positivity
  dsimp only
  rw [mul_assoc,← sq,mul_comm]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2)
    (Real.exp_pos _).le

theorem pEnvSum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ}
    (e : ∀ i, PEnvelope M (F i)) : PEnvelope M (fun x => ∑ i, F i x) := by
  unfold PEnvelope at e
  choose G H h using e
  refine ⟨fun x => ∑ i, G i x,fun x => ∑ i, H i x,?_⟩
  intro x
  refine ⟨HasDerivAt.fun_sum (fun i _ => (h i x).1),
    HasDerivAt.fun_sum (fun i _ => (h i x).2.1),?_,?_,?_⟩
  · rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h i x).2.2.1)
  · exact sum_nonneg fun i _ => (h i x).2.2.2.1
  rw [mul_sum]
  exact sum_le_sum fun i _ => (h i x).2.2.2.2

/-- The log slope is the normalized first moment. Its derivative is the
normalized second moment minus the square of the slope. Both terms lie
between zero and M², giving a global Lipschitz bound. -/
theorem pEnvLog (e : PEnvelope M f) (pos : ∀ x, 0 < f x) :
    Differentiable ℝ (fun z => Real.log (f z)) ∧
    ∀ x y : ℝ, |deriv (fun z => Real.log (f z)) x - deriv (fun z => Real.log (f z)) y|
      ≤ M^2 * |x-y| := by
  obtain ⟨g,h,k⟩ := e
  have dl (x : ℝ) : HasDerivAt (fun z => Real.log (f z)) (g x/f x) x :=
    (k x).1.log (pos x).ne'
  refine ⟨fun x => (dl x).differentiableAt,?_⟩
  let v := fun x => g x / f x
  have dv (x : ℝ) : HasDerivAt v (h x/f x - (v x)^2) x := by
    have n := (pos x).ne'
    convert (k x).2.1.div (k x).1 n using 1
    unfold v
    field_simp
  have bd (x : ℝ) : ‖deriv v x‖ ≤ M^2 := by
    obtain ⟨_,_,a,b,c⟩ := k x
    have u : |v x| ≤ M := by
      rw [show v x = g x/f x from rfl,abs_div,abs_of_pos (pos x)]
      exact (div_le_iff₀ (pos x)).mpr a
    have sqb := sq_le_sq' (abs_le.mp u).1 (abs_le.mp u).2
    have w := (div_le_iff₀ (pos x)).mpr c
    rw [Real.norm_eq_abs,(dv x).deriv]
    exact abs_le.mpr ⟨by linarith [div_nonneg b (pos x).le],by linarith [sq_nonneg (v x)]⟩
  intro x y
  rw [(dl x).deriv,(dl y).deriv]
  have u := Convex.norm_image_sub_le_of_norm_deriv_le (f:=v) (𝕜:=ℝ)
    (fun z _ => (dv z).differentiableAt) (fun z _ => bd z)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using u

/-- Dividing a sum by the number of permutations adds a constant to
its log, so the curvature bound is independent of that count. -/
theorem pEnvRatio {g : ℝ → ℝ} {c : ℝ}
    (e : PEnvelope M f) (d : PEnvelope M g) (fp : ∀ x, 0 < f x)
    (gp : ∀ x, 0 < g x) (cp : 0 < c) :
    Differentiable ℝ (fun z => Real.log (f z / (g z/c))) ∧
    ∀ x y : ℝ, |deriv (fun z => Real.log (f z / (g z/c))) x -
      deriv (fun z => Real.log (f z / (g z/c))) y| ≤ 2*M^2 * |x-y| := by
  obtain ⟨a,b⟩ := pEnvLog e fp
  obtain ⟨u,v⟩ := pEnvLog d gp
  have form : (fun z => Real.log (f z / (g z/c))) =
      fun z => Real.log (f z) - (Real.log (g z) - Real.log c) := by
    funext z
    rw [Real.log_div (fp z).ne' (div_pos (gp z) cp).ne', Real.log_div (gp z).ne' cp.ne']
  rw [form]
  have diff (x : ℝ) :
      HasDerivAt (fun z => Real.log (f z) - (Real.log (g z) - Real.log c))
        (deriv (fun z => Real.log (f z)) x - deriv (fun z => Real.log (g z)) x) x :=
    (a x).hasDerivAt.sub ((u x).hasDerivAt.sub_const (Real.log c))
  refine ⟨fun x => (diff x).differentiableAt,?_⟩
  intro x y
  rw [(diff x).deriv,(diff y).deriv,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (b x y) (v x y)).trans_eq (by ring))

#print axioms pEnvZero
#print axioms pEnvExp
#print axioms pEnvSum
#print axioms pEnvLog
#print axioms pEnvRatio
end Pairing.Work.Growth
