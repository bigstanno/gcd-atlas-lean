import Limits
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace Arrival

lemma kernel_eq (s : ℝ) (i j : ℕ) : kernel s i j =
    (((Nat.gcd (i+1) (j+1):ℝ)^2)/(size i * size j))^s := by
  have p := sizePos i
  have q := sizePos j
  have h : 0 ≤ (Nat.gcd (i+1) (j+1):ℝ) := by positivity
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow p.le q.le,
    ← Real.rpow_natCast_mul h, kernel,geom]
  change size i^(-s)*size j^(-s)*_ = _
  rw [Real.rpow_neg p.le,Real.rpow_neg q.le]
  norm_num; ring

lemma quad_eq (s : ℝ) (q : ℕ) :
    Q s q = ∑ i ∈ Finset.range (M q), ∑ j ∈ Finset.range (M q),
      if i=j then 0 else v s q i * kernel s i j * v s q j := by
  unfold Q quad
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold kernel
  split <;> ring

lemma normPos (s : ℝ) (q : ℕ) : 0 < norm s q := by
  have := sizePos (M q)
  unfold norm; positivity

theorem finite_limit {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun q => Q s q / E s q) along (𝓝 (PrimeAtlas.C s / PrimeAtlas.Y s)) := by
  apply ((limQ hs).div (limE hs) (denom_estimate hs).1.ne').congr'
  exact Eventually.of_forall fun q => mul_div_mul_left _ _ (normPos s q).ne'

lemma continuous_kernel (i j : ℕ) : Continuous (fun s => kernel s i j) := by
  have h (k : ℕ) : Continuous (fun s => powN k s) :=
    continuous_const.rpow continuous_id.neg (fun _ => Or.inl (sizePos k).ne')
  have g : 0 < (Nat.gcd (i+1) (j+1):ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (Nat.succ_pos i)
  exact ((h i).mul (h j)).mul (continuous_const.rpow (continuous_const.mul continuous_id)
    (fun _ => Or.inl g.ne'))

lemma continuous_score (q : ℕ) : Continuous (fun s => Q s q - E s q) := by
  have hv (i : ℕ) : Continuous (fun s => v s q i) := continuous_kernel _ _
  refine Continuous.sub (f := fun s => Q s q) (g := fun s => E s q) ?_ ?_
  · simp_rw [quad_eq]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    by_cases h : i=j
    · simp [h]; exact continuous_const
    · simp only [h,ite_false]; exact ((hv i).mul (continuous_kernel i j)).mul (hv j)
  unfold E
  refine Continuous.mul (f := fun s => edges s (M q) / M q) (g := fun s => cross (M q) (v s q)/(2*(q:ℝ))) ?_ ?_
  · refine (continuous_const.mul (g := fun s =>
      ∑ i ∈ Finset.range (M q), ∑ j ∈ Finset.range (M q), if j < i then kernel s i j else 0)
      ?_).div_const _
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    by_cases h : j < i
    · simp only [h,ite_true]; exact continuous_kernel i j
    · simp [h]; exact continuous_const
  unfold cross
  apply Continuous.div_const
  exact ((continuous_finsetSum _ (fun i _ => hv i)).pow 2).sub
    (continuous_finsetSum _ (fun i _ => (hv i).pow 2))

def diff (s : ℝ) := numerator s - denominator s
lemma cont : ContinuousOn diff strip := by
  have h : IsOpen strip := isOpen_Ioo
  have c := mixC.convex (fun _ hx => numerator_pos hx)
  exact ((c.continuousOn h).rexp.congr (fun _ hx => (Real.exp_log (numerator_pos hx)).symm)).sub
    ((convexY.continuousOn h).rexp.congr (fun _ hx => (Real.exp_log (denom_estimate hx).1).symm))

theorem signs {r : ℝ} (hr : r ∈ Ioo lo hi) (h : numerator r = denominator r) :
    (∀ a ∈ Ioo (1/2:ℝ) r, 0 < diff a) ∧ (∀ b ∈ Ioo r (1:ℝ), diff b < 0) := by
  have e := table Euler.certified
  have l : 0 < diff lo := sub_pos.mpr (lt_of_le_of_lt e.loU (lt_of_lt_of_le (by norm_num) e.loL))
  have u : diff hi < 0 := sub_neg.mpr (lt_of_le_of_lt e.hiU (lt_of_lt_of_le (by norm_num) e.hiL))
  have h1 : 1/2 < lo := by norm_num [lo]
  have h2 : hi < 1 := by norm_num [hi]
  have rs : r ∈ strip := ⟨h1.trans hr.1,hr.2.trans h2⟩
  have uniq (x : ℝ) (xs : x ∈ strip) (eq : diff x = 0) : x=r :=
    PrimeAtlas.unique_equality.unique ⟨xs,sub_eq_zero.mp eq⟩ ⟨rs,h⟩
  constructor
  · intro a ha
    by_contra! bad
    have sub : Ioo (1/2:ℝ) r ⊆ strip := fun _ hx => ⟨hx.1,hx.2.trans rs.2⟩
    obtain ⟨x,hx,eq⟩ := isPreconnected_Ioo.intermediate_value ha (show lo ∈ Ioo (1/2:ℝ) r from ⟨h1,hr.1⟩)
      (cont.mono sub) (show (0:ℝ) ∈ Icc (diff a) (diff lo) from ⟨bad,l.le⟩)
    exact hx.2.ne (uniq x (sub hx) eq)
  · intro b hb
    by_contra! bad
    have sub : Ioo r (1:ℝ) ⊆ strip := fun _ hx => ⟨rs.1.trans hx.1,hx.2⟩
    obtain ⟨x,hx,eq⟩ := isPreconnected_Ioo.intermediate_value (show hi ∈ Ioo r (1:ℝ) from ⟨hr.2,h2⟩)
      hb (cont.mono sub) (show (0:ℝ) ∈ Icc (diff hi) (diff b) from ⟨u.le,bad⟩)
    exact hx.1.ne (uniq x (sub hx) eq).symm
end Arrival
