import ABDigit
import ABIdentity

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

def acNatSum (m : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) m

/-- Apply the log-two bound after centering to avoid inflating the subtraction
error. The test compares natural numbers throughout. -/
def acCheck (m : ℕ) (f g : Bool → ℕ → ℕ) (up : Bool) : Bool :=
  let L := if up then 6932 else 6931
  let lhs := 50 * L^2 * (m * acNatSum m (fun i => f up i * g up i))
  let rhs := 41 * (10000 * acK)^2 * (m^2 * (m-1)) +
    50 * L^2 * (acNatSum m (f (!up)) * acNatSum m (g (!up)))
  if up then Nat.ble (lhs+1) rhs else Nat.ble (rhs+1) lhs

private theorem acCastSum (m : ℕ) (f : ℕ → ℕ) :
    (acNatSum m f : ℝ) = ∑ i ∈ range m, (f i:ℝ) := by
  induction m with
  | zero => simp [acNatSum]
  | succ m h =>
    change (↑(acNatSum m f + f m) : ℝ) = _
    rw [Nat.cast_add, h, sum_range_succ]

private theorem acShift (m : ℕ) (f g : ℕ → ℝ) (a b : ℝ) :
    abCross m (fun i => f i + a) (fun i => g i + b) = abCross m f g := by
  unfold abCross
  simp only [add_mul, mul_add, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_mul, ← mul_sum]
  ring

theorem acIdentity {m : ℕ} (hm : 2 ≤ m) :
    abC m * ((m:ℝ)^2 * ((m:ℝ)-1)) = 2 * abCross m (acF m) (acT m) := by
  have hf : acF m = fun i => ((m:ℝ)*abLog i - 2*abGRow m i) + (m:ℝ)*abLog m := by
    funext i; unfold acF; ring
  have hg : acT m = fun i => (abLog i - 2*abIn m i) + abLog m := by
    funext i; unfold acT; ring
  rw [abIdentity hm, hf, hg, acShift]

private theorem acSumBox {m : ℕ} (F : ℕ → ℝ) (f : Bool → ℕ → ℕ) (s : ℝ)
    (h : ∀ i < m, (f false i:ℝ)*s ≤ F i ∧ F i ≤ (f true i:ℝ)*s) :
    (acNatSum m (f false):ℝ)*s ≤ ∑ i ∈ range m, F i ∧
      (∑ i ∈ range m, F i) ≤ (acNatSum m (f true):ℝ)*s := by
  rw [acCastSum, acCastSum, sum_mul, sum_mul]
  exact ⟨sum_le_sum fun i hi => (h i (mem_range.mp hi)).1,
    sum_le_sum fun i hi => (h i (mem_range.mp hi)).2⟩

private theorem acProdBox {a b c d : ℕ} {x y : ℝ}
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

private theorem acBounds {m : ℕ} (f g : Bool → ℕ → ℕ)
    (hf : ∀ i < m, (f false i:ℝ)*acStep ≤ acF m i ∧ acF m i ≤ (f true i:ℝ)*acStep)
    (hg : ∀ i < m, (g false i:ℝ)*acStep ≤ acT m i ∧ acT m i ≤ (g true i:ℝ)*acStep) :
    ((↑(m * acNatSum m (fun i => f false i * g false i)):ℝ) -
      ↑(acNatSum m (f true) * acNatSum m (g true))) * acStep^2 ≤
      abCross m (acF m) (acT m) ∧
    abCross m (acF m) (acT m) ≤
      ((↑(m * acNatSum m (fun i => f true i * g true i)):ℝ) -
      ↑(acNatSum m (f false) * acNatSum m (g false))) * acStep^2 := by
  have h := acSumBox (m := m) (fun i => acF m i * acT m i)
    (fun b i => f b i * g b i) (acStep^2) fun i hi => acProdBox (hf i hi) (hg i hi)
  have p := acProdBox (acSumBox _ _ _ hf) (acSumBox _ _ _ hg)
  have ml := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α := ℝ) m)
  have mu := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℝ) m)
  unfold abCross
  rw [Nat.cast_mul m, Nat.cast_mul m]
  constructor
  · linarith only [ml, p.2]
  · linarith only [mu, p.1]

private theorem acCertLo {u v d : ℕ}
    (h : 41*(10000*acK)^2*d + 50*6931^2*v < 50*6931^2*u) :
    41/25*(d:ℝ) < 2*(((u:ℝ)-v)*acStep^2) := by
  have h' : 41*(10000*(acK:ℝ))^2*d + 50*(6931:ℝ)^2*v < 50*6931^2*u :=
    by exact_mod_cast h
  let s : ℝ := 6931/(10000*acK)
  have hk : 0 < (acK:ℝ) := by norm_num [acK]
  have hl : s ≤ acStep := by
    unfold s acStep
    field_simp
    linarith only [Real.log_two_gt_d9]
  have hb : 41/25*(d:ℝ) < 2*(((u:ℝ)-v)*s^2) := by
    unfold s
    field_simp
    linarith only [h']
  have hu : 0 ≤ (u:ℝ)-v := by
    by_contra! hn
    have hx := mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg s)
    linarith only [hb, hx, Nat.cast_nonneg (α := ℝ) d]
  exact hb.trans_le (by gcongr)

private theorem acCertHi {u v d : ℕ} (hd : 0 < (d:ℝ))
    (h : 50*6932^2*u < 41*(10000*acK)^2*d + 50*6932^2*v) :
    2*(((u:ℝ)-v)*acStep^2) < 41/25*(d:ℝ) := by
  have h' : 50*(6932:ℝ)^2*u < 41*(10000*(acK:ℝ))^2*d + 50*6932^2*v :=
    by exact_mod_cast h
  let s : ℝ := 6932/(10000*acK)
  have hk : 0 < (acK:ℝ) := by norm_num [acK]
  have hl : acStep ≤ s := by
    unfold s acStep
    field_simp
    linarith only [Real.log_two_lt_d9]
  have hb : 2*(((u:ℝ)-v)*s^2) < 41/25*(d:ℝ) := by
    unfold s
    field_simp
    linarith only [h']
  by_cases hu : 0 ≤ (u:ℝ)-v
  · have hs := acStepPos
    exact lt_of_le_of_lt (by gcongr) hb
  · have hx := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hu).le (sq_nonneg acStep)
    linarith only [hd, hx]

/-- Certify either strict comparison with 41/25 from nonnegative endpoint
enclosures for each shifted row and incoming log weight. -/
theorem acScore {m : ℕ} (hm : 2 ≤ m) (f g : Bool → ℕ → ℕ)
    (hf : ∀ i < m, (f false i:ℝ)*acStep ≤ acF m i ∧ acF m i ≤ (f true i:ℝ)*acStep)
    (hg : ∀ i < m, (g false i:ℝ)*acStep ≤ acT m i ∧ acT m i ≤ (g true i:ℝ)*acStep)
    (up : Bool) (test : acCheck m f g up = true) :
    if up then abC m < 41/25 else 41/25 < abC m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (m:ℝ)^2 * ((m:ℝ)-1) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  have ed : (↑(m^2 * (m-1) : ℕ) : ℝ) = (m:ℝ)^2 * ((m:ℝ)-1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_pow, Nat.cast_one]
  have b := acBounds f g hf hg
  cases up
  · simp only [acCheck, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.ble_eq] at test
    change 41/25 < abC m
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [acIdentity hm, ← ed]
    exact (acCertLo (Nat.lt_of_succ_le test)).trans_le
      (mul_le_mul_of_nonneg_left b.1 (by norm_num))
  · simp only [acCheck, ↓reduceIte, Bool.not_true, Nat.ble_eq] at test
    change abC m < 41/25
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [acIdentity hm, ← ed]
    exact (mul_le_mul_of_nonneg_left b.2 (by norm_num)).trans_lt
      (acCertHi (ed.trans_gt hd) (Nat.lt_of_succ_le test))

#print axioms acIdentity
#print axioms acScore
end Pairing.Work.Growth
