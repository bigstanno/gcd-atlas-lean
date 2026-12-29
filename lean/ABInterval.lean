import ABCompute
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

attribute [local irreducible] abC

/- Local versions of the finite sum inequalities in ABScore for a variable two-sided interval. -/
private theorem afCastSum (m : ℕ) (f : ℕ → ℕ) :
    (acNatSum m f : ℝ) = ∑ i ∈ range m, (f i:ℝ) := by
  induction m with
  | zero => simp [acNatSum]
  | succ m h =>
    change (↑(acNatSum m f + f m) : ℝ) = _
    rw [Nat.cast_add, h, sum_range_succ]

private theorem afSumBox {m : ℕ} (F : ℕ → ℝ) (f : Bool → ℕ → ℕ) (s : ℝ)
    (h : ∀ i < m, (f false i:ℝ)*s ≤ F i ∧ F i ≤ (f true i:ℝ)*s) :
    (acNatSum m (f false):ℝ)*s ≤ ∑ i ∈ range m, F i ∧
      (∑ i ∈ range m, F i) ≤ (acNatSum m (f true):ℝ)*s := by
  rw [afCastSum, afCastSum, sum_mul, sum_mul]
  exact ⟨sum_le_sum fun i hi => (h i (mem_range.mp hi)).1,
    sum_le_sum fun i hi => (h i (mem_range.mp hi)).2⟩

private theorem afProdBox {a b c d : ℕ} {x y : ℝ}
    (hx : (a:ℝ)*acStep ≤ x ∧ x ≤ (b:ℝ)*acStep)
    (hy : (c:ℝ)*acStep ≤ y ∧ y ≤ (d:ℝ)*acStep) :
    (↑(a*c) : ℝ)*acStep^2 ≤ x*y ∧ x*y ≤ (↑(b*d) : ℝ)*acStep^2 := by
  have hs := acStepPos
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  have hy0 : 0 ≤ y := le_trans (by positivity) hy.1
  have hl := mul_le_mul hx.1 hy.1 (by positivity) hx0
  have hu := mul_le_mul hx.2 hy.2 hy0 (by positivity)
  rw [Nat.cast_mul, Nat.cast_mul]
  constructor <;> linarith only [hl, hu]

private theorem afBounds {m : ℕ} (f g : Bool → ℕ → ℕ)
    (hf : ∀ i < m, (f false i:ℝ)*acStep ≤ acF m i ∧ acF m i ≤ (f true i:ℝ)*acStep)
    (hg : ∀ i < m, (g false i:ℝ)*acStep ≤ acT m i ∧ acT m i ≤ (g true i:ℝ)*acStep) :
    ((↑(m * acNatSum m (fun i => f false i * g false i)):ℝ) -
      ↑(acNatSum m (f true) * acNatSum m (g true))) * acStep^2 ≤
      abCross m (acF m) (acT m) ∧
    abCross m (acF m) (acT m) ≤
      ((↑(m * acNatSum m (fun i => f true i * g true i)):ℝ) -
      ↑(acNatSum m (f false) * acNatSum m (g false))) * acStep^2 := by
  have h := afSumBox (m := m) (fun i => acF m i * acT m i)
    (fun b i => f b i * g b i) (acStep^2) fun i hi => afProdBox (hf i hi) (hg i hi)
  have p := afProdBox (afSumBox _ _ _ hf) (afSumBox _ _ _ hg)
  have ml := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α := ℝ) m)
  have mu := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℝ) m)
  unfold abCross
  rw [Nat.cast_mul m, Nat.cast_mul m]
  constructor
  · linarith only [ml, p.2]
  · linarith only [mu, p.1]


def afTest (m a b : ℕ) : Bool :=
  let f := acFlo acR m
  let g := acTlo m
  let d := (10000 * acK)^2 * (m^2*(m-1))
  let u := fun j => m * acNatSum m (fun i => f j i * g j i)
  let v := fun j => acNatSum m (f j) * acNatSum m (g j)
  Nat.ble (a*d + 2000*6931^2*v true + 1) (2000*6931^2*u false) &&
  Nat.ble (2000*6932^2*u true + 1) (b*d + 2000*6932^2*v false)

private theorem afLo {a u v d : ℕ}
    (h : a*(10000*acK)^2*d + 2000*6931^2*v < 2000*6931^2*u) :
    (a:ℝ)/1000*(d:ℝ) < 2*(((u:ℝ)-v)*acStep^2) := by
  have h' : (a:ℝ)*(10000*(acK:ℝ))^2*d + 2000*(6931:ℝ)^2*v < 2000*6931^2*u :=
    by exact_mod_cast h
  let s : ℝ := 6931/(10000*acK)
  have hk : 0 < (acK:ℝ) := by norm_num [acK]
  have hl : s ≤ acStep := by unfold s acStep; field_simp; linarith only [Real.log_two_gt_d9]
  have hb : (a:ℝ)/1000*(d:ℝ) < 2*(((u:ℝ)-v)*s^2) := by
    unfold s; field_simp; linarith only [h']
  have hu : 0 ≤ (u:ℝ)-v := by
    by_contra! hn
    have hx := mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg s)
    linarith only [hb, hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) d)]
  exact hb.trans_le (by gcongr)

private theorem afHi {b u v d : ℕ} (hd : 0 < (d:ℝ)) (hb : 0 < b)
    (h : 2000*6932^2*u < b*(10000*acK)^2*d + 2000*6932^2*v) :
    2*(((u:ℝ)-v)*acStep^2) < (b:ℝ)/1000*(d:ℝ) := by
  have h' : 2000*(6932:ℝ)^2*u < (b:ℝ)*(10000*(acK:ℝ))^2*d + 2000*6932^2*v :=
    by exact_mod_cast h
  let s : ℝ := 6932/(10000*acK)
  have hk : 0 < (acK:ℝ) := by norm_num [acK]
  have hl : acStep ≤ s := by unfold s acStep; field_simp; linarith only [Real.log_two_lt_d9]
  have hbound : 2*(((u:ℝ)-v)*s^2) < (b:ℝ)/1000*(d:ℝ) := by
    unfold s; field_simp; linarith only [h']
  by_cases hu : 0 ≤ (u:ℝ)-v
  · have hs := acStepPos
    exact lt_of_le_of_lt (by gcongr) hbound
  · have hx := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hu).le (sq_nonneg acStep)
    linarith only [mul_pos (Nat.cast_pos.mpr hb) hd, hx]

theorem afInterval (m a b : ℕ) (hm : 2 ≤ m) (hs : m < 1024) (hb : 0 < b)
    (test : afTest m a b = true) :
    (a:ℝ)/1000 < abC m ∧ abC m < (b:ℝ)/1000 := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (m:ℝ)^2 * ((m:ℝ)-1) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  have ed : (↑(m^2 * (m-1) : ℕ) : ℝ) = (m:ℝ)^2 * ((m:ℝ)-1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_pow, Nat.cast_one]
  have bounds := afBounds (m:=m) (acFlo acR m) (acTlo m)
    (fun i hi => acFloBox acR m i hi (acEvalBox m 10 (i+1) (by omega)
      (by norm_num; omega) (by omega))) (acTloBox m)
  simp only [afTest, Bool.and_eq_true, Nat.ble_eq] at test
  constructor
  · apply (mul_lt_mul_iff_left₀ hd).mp
    rw [acIdentity hm, ← ed]
    have t := Nat.lt_of_succ_le test.1
    rw [← Nat.mul_assoc a] at t
    exact (afLo t).trans_le (mul_le_mul_of_nonneg_left bounds.1 (by norm_num))
  · apply (mul_lt_mul_iff_left₀ hd).mp
    rw [acIdentity hm, ← ed]
    have t := Nat.lt_of_succ_le test.2
    rw [← Nat.mul_assoc b] at t
    exact (mul_le_mul_of_nonneg_left bounds.2 (by norm_num)).trans_lt (afHi (ed.trans_gt hd) hb t)

theorem af18 : 1595/1000 < abC 17 ∧ abC 17 < 1615/1000 := by
  exact_mod_cast afInterval 17 1595 1615 (by decide) (by decide) (by decide) (by decide +kernel)
theorem af22 : 977/1000 < abC 21 ∧ abC 21 < 999/1000 := by
  exact_mod_cast afInterval 21 977 999 (by decide) (by decide) (by decide) (by decide +kernel)
theorem af26 : 1157/1000 < abC 25 ∧ abC 25 < 1181/1000 := by
  exact_mod_cast afInterval 25 1157 1181 (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms af18
#print axioms af22
#print axioms af26
end Pairing.Work.Growth
