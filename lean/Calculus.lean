import Certificates
open Set Filter
noncomputable section
namespace Atlas.Euler
def f (r x : ℝ) := x^(-r)
def g (r x : ℝ) := -r*f (r+1) x
def j (r x : ℝ) := r*(r+1)*f (r+2) x
def k (r x : ℝ) := -(r*(r+1)*(r+2))*f (r+3) x
def l (r x : ℝ) := r*(r+1)*(r+2)*(r+3)*f (r+4) x
def primF (r x : ℝ) := f (r-1) x / (1-r)
def R (r x h : ℝ) := primF r (x+h)-primF r x -
  h*(f r x+f r (x+h))/2 + h^2*(g r (x+h)-g r x)/12
def S (r x h : ℝ) := (f r (x+h)-f r x)/2 - h*g r (x+h)/2 +
  h*(g r (x+h)-g r x)/6 + h^2*j r (x+h)/12
def T (r x h : ℝ) := (g r (x+h)-g r x)/6 - h*j r (x+h)/6 + h^2*k r (x+h)/12

variable {x h r : ℝ}
lemma df (a : 0 < x+h) (r : ℝ) : HasDerivAt (fun t => f r (x+t)) (g r (x+h)) h := by
  apply (((hasDerivAt_id' h).const_add x).rpow_const (p := -r) (.inl a.ne')).congr_deriv
  simp [g,f,sub_eq_add_neg,add_comm]
lemma dg (a : 0 < x+h) (r : ℝ) : HasDerivAt (fun t => g r (x+t)) (j r (x+h)) h := by
  apply ((df a (r+1)).const_mul (-r)).congr_deriv
  unfold g j; rw [show r+1+1=r+2 by ring]; ring
lemma dj (a : 0 < x+h) (r : ℝ) : HasDerivAt (fun t => j r (x+t)) (k r (x+h)) h := by
  apply ((df a (r+2)).const_mul (r*(r+1))).congr_deriv
  unfold g k; rw [show r+2+1=r+3 by ring]; ring
lemma dk (a : 0 < x+h) (r : ℝ) : HasDerivAt (fun t => k r (x+t)) (l r (x+h)) h := by
  apply ((df a (r+3)).const_mul (-(r*(r+1)*(r+2)))).congr_deriv
  unfold g l; rw [show r+3+1=r+4 by ring]; ring
lemma dp (a : 0 < x+h) (b : r ≠ 1) :
    HasDerivAt (fun t => primF r (x+t)) (f r (x+h)) h := by
  apply ((df a (r-1)).div_const (1-r)).congr_deriv
  rw [g,sub_add_cancel,neg_sub]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr b.symm)

lemma dR (a : 0 < x+h) (b : r ≠ 1) : HasDerivAt (R r x) (S r x h) h := by
  have i := hasDerivAt_id' h
  apply ((((dp a b).sub_const (primF r x)).sub
    ((i.mul ((df a r).const_add (f r x))).div_const 2)).add
    (((i.pow 2).mul ((dg a r).sub_const (g r x))).div_const 12)).congr_deriv
  unfold S; norm_num; ring
lemma dS (a : 0 < x+h) (r : ℝ) : HasDerivAt (S r x) (T r x h) h := by
  have i := hasDerivAt_id' h
  apply ((((((df a r).sub_const (f r x)).div_const 2).sub ((i.mul (dg a r)).div_const 2)).add
    ((i.mul ((dg a r).sub_const (g r x))).div_const 6)).add
    (((i.pow 2).mul (dj a r)).div_const 12)).congr_deriv
  unfold T; norm_num; ring
lemma dT (a : 0 < x+h) (r : ℝ) : HasDerivAt (T r x) (h^2*l r (x+h)/12) h := by
  have i := hasDerivAt_id' h
  apply (((((dg a r).sub_const (g r x)).div_const 6).sub ((i.mul (dj a r)).div_const 6)).add
    (((i.pow 2).mul (dk a r)).div_const 12)).congr_deriv
  norm_num; ring

lemma inc {u v : ℝ → ℝ} (der : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (v t) t)
    (nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ v t) : MonotoneOn u (Icc 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => (der t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => nn t (interior_subset ht))

lemma integrate {u v : ℝ → ℝ} {c : ℝ} (z : u 0 = 0)
    (der : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (v t) t)
    (bound : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ v t ∧ v t ≤ c)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ u t ∧ u t ≤ c := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h1 := inc der (fun t h => (bound t h).1) hz ht ht.1
  have h2 := inc (fun t h => (((hasDerivAt_id' t).const_mul c).sub (der t h)))
    (fun t h => by simpa using (sub_nonneg.mpr (bound t h).2)) hz ht ht.1
  simp only [Pi.sub_apply,z,mul_zero,sub_zero] at h1 h2
  exact ⟨h1,(sub_nonneg.mp h2).trans (mul_le_of_le_one_right
    ((bound 0 hz).1.trans (bound 0 hz).2) ht.2)⟩

lemma cell (a : 0 < x) (p : 0 < r) (b : r ≠ 1) :
    0 ≤ R r x 1 ∧ R r x 1 ≤ (k r (x+1)-k r x)/12 := by
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := add_pos_of_pos_of_nonneg a ht.1
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ l r (x+t) := by
    have := hx t ht; unfold l f; positivity
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have ho : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have bt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      0 ≤ T r x t ∧ T r x t ≤ (k r (x+1)-k r x)/12 := by
    have z : T r x 0 = 0 := by simp [T]
    have left := inc (fun u hu => dT (hx u hu) r)
      (fun u hu => by have := hl u hu; positivity) hz ht ht.1
    have right := inc (fun u hu => ((dk (hx u hu) r).div_const 12).sub (dT (hx u hu) r))
      (fun u hu => by
        have le : u^2 ≤ 1 := by nlinarith [hu.1,hu.2]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_right (mul_le_of_le_one_left (hl u hu) le)
          (by norm_num))) hz ht ht.1
    have up := inc (fun u hu => dk (hx u hu) r) hl ht ho ht.2
    simp only [Pi.sub_apply,z,add_zero,sub_zero] at left right
    exact ⟨left,by linarith⟩
  exact integrate (by simp [R]) (fun t ht => dR (hx t ht) b)
    (integrate (by simp [S]) (fun t ht => dS (hx t ht) r) bt) 1 ho
end Atlas.Euler
