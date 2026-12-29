import Primitive
open Set Filter
noncomputable section
namespace Atlas
def Mix (down : Bool) (f : ℝ → ℝ) : Prop :=
  ∃ (I : Type) (c r : I → ℝ), (∀ i, 0 ≤ c i) ∧ (down = true → ∀ i, r i ≤ 0) ∧
    ∀ s ∈ strip, HasSum (fun i => c i * Real.exp (r i*s)) (f s)

variable {d : Bool} {f g : ℝ → ℝ}
lemma Mix.congr (hf : Mix d f) (h : ∀ s ∈ strip, f s = g s) : Mix d g := by
  obtain ⟨I,c,r,a,b,t⟩ := hf
  exact ⟨I,c,r,a,b,fun s hs => h s hs ▸ t s hs⟩

lemma Mix.add (hf : Mix d f) (hg : Mix d g) : Mix d (fun s => f s + g s) := by
  obtain ⟨I,c,r,a,b,t⟩ := hf
  obtain ⟨J,k,u,e,l,v⟩ := hg
  refine ⟨I ⊕ J,Sum.elim c k,Sum.elim r u,?_,?_,?_⟩
  · rintro (i|j); exact a i; exact e j
  · rintro h (i|j); exact b h i; exact l h j
  · intro s hs
    exact HasSum.sum (t s hs) (v s hs)

lemma Mix.mul (hf : Mix d f) (hg : Mix d g) : Mix d (fun s => f s * g s) := by
  obtain ⟨I,c,r,a,b,t⟩ := hf
  obtain ⟨J,k,u,e,l,v⟩ := hg
  refine ⟨I × J,fun p => c p.1*k p.2,fun p => r p.1+u p.2,
    fun p => mul_nonneg (a _) (e _),fun h p => add_nonpos (b h _) (l h _),?_⟩
  intro s hs
  apply ((t s hs).mul (v s hs) ((t s hs).summable.mul_of_nonneg (v s hs).summable
    (fun i => mul_nonneg (a i) (Real.exp_pos _).le)
    (fun j => mul_nonneg (e j) (Real.exp_pos _).le))).congr_fun
  intro p
  rw [add_mul,Real.exp_add]; ring

lemma atom (d : Bool) (c r : ℝ) (hc : 0 ≤ c) (hr : d = true → r ≤ 0) :
    Mix d (fun s => c * Real.exp (r*s)) :=
  ⟨Unit,fun _ => c,fun _ => r,fun _ => hc,fun h _ => hr h,
    fun s _ => by simp⟩
lemma constant (d : Bool) (c : ℝ) (h : 0 ≤ c) : Mix d (fun _ => c) := by
  simpa using atom d c 0 h (by simp)

lemma Mix.anti (hf : Mix true f) : AntitoneOn f strip := by
  obtain ⟨I,c,r,a,b,t⟩ := hf
  intro x hx y hy le
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left le (b rfl i))) (a i)) (t y hy) (t x hx)

lemma Mix.convex (hf : Mix d f) (pos : ∀ s ∈ strip, 0 < f s) :
    ConvexOn ℝ strip (fun s => Real.log (f s)) := by
  obtain ⟨I,c,r,p,_,t⟩ := hf
  have cv : Convex ℝ strip := convex_Ioo _ _
  refine ⟨cv, ?_⟩
  intro x hx y hy a b ha hb hab
  have hm := cv hx hy ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  let m := a*x+b*y
  let u := Real.log (f x)
  let v := Real.log (f y)
  let w := a*u+b*v
  have lim : f m / Real.exp w ≤ a*(f x / Real.exp u) + b*(f y / Real.exp v) := by
    refine hasSum_le ?_ ((t m hm).div_const _) ((((t x hx).div_const _).mul_left a).add
      (((t y hy).div_const _).mul_left b))
    intro i
    have h := convexOn_exp.2 (mem_univ (r i*x-u)) (mem_univ (r i*y-v)) ha hb hab
    simp only [smul_eq_mul] at h
    rw [show a*(r i*x-u)+b*(r i*y-v)=r i*m-w by unfold m w; ring] at h
    simp only [mul_div_assoc,← Real.exp_sub]
    exact (mul_le_mul_of_nonneg_left h (p i)).trans (by apply le_of_eq; ring)
  rw [show Real.exp u = f x from Real.exp_log (pos x hx),
      show Real.exp v = f y from Real.exp_log (pos y hy),
      div_self (pos x hx).ne', div_self (pos y hy).ne',mul_one,mul_one,hab] at lim
  exact (Real.log_le_iff_le_exp (pos m hm)).2 ((div_le_one (Real.exp_pos w)).1 lim)

def u2 (s : ℝ) := (2:ℝ)^(-2*s)
lemma uLess {s : ℝ} (hs : s ∈ strip) : u2 s < 1 := by
  have a := hs.1
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
lemma mixU : Mix true u2 := by
  apply (atom true 1 (Real.log 2 * (-2)) (by norm_num)
    (fun _ => mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg (by norm_num)) (by norm_num))).congr
  intro s _
  rw [u2,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),one_mul,mul_assoc]
lemma mixGeom : Mix true (fun s => 1/(1-u2 s)) := by
  refine ⟨ℕ,fun _ => 1,fun i => (Real.log 2 * (-2)) * i,fun _ => zero_le_one,?_,?_⟩
  · intro _ i
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (Real.log_nonneg (by norm_num)) (by norm_num)) (by positivity)
  intro s hs
  simp only [one_div]
  apply (hasSum_geometric_of_lt_one (by unfold u2; positivity) (uLess hs)).congr_fun
  intro i
  rw [u2,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),one_mul,← Real.exp_natCast_mul]
  congr 1; ring
end Atlas
