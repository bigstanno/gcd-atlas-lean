import AVSWin
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

/-- Above exponent eight the half-power correction is small enough to
sharpen the bound for the uncorrected prediction. -/
theorem avsAccurate (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (far : 3*p ≤ q)
    (ha : 8 ≤ a) (tie : nScore a (2*(p*q)) = 1)
    (small : 576 * (p:ℝ)^2 * ((2:ℝ)/3)^a < 1) :
    (avsCenter p q - a)*Real.log p ≤ 3/2*((2:ℝ)/3)^a := by
  have pr : (3:ℝ) ≤ p := by exact_mod_cast pg
  have tp : 0 < ((2:ℝ)/3)^a := by positivity
  have low : 5184 * ((2:ℝ)/3)^a ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 5184 ≤ 576*(p:ℝ)^2) tp.le).trans small.le
  have w : ((1:ℝ)/2)^a ≤ 1/8*((2:ℝ)/3)^a := by
    have c : ((3:ℝ)/4)^a ≤ 1/8 := by
      refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<3/4)
        (by norm_num) ha).trans ?_
      norm_num
    have k := mul_le_mul_of_nonneg_right c tp.le
    rw [← Real.mul_rpow (by norm_num) (by norm_num),
      show (3:ℝ)/4 * (2/3) = 1/2 by norm_num] at k
    exact k
  have e := (abs_le.mp (avsAt hp hq pg far (by linarith : 2 ≤ a) tie small).2.2).2
  rw [avsSquare] at e
  linarith only [e,w,tp,mul_le_mul_of_nonneg_right small.le tp.le,
    mul_le_mul_of_nonneg_right low tp.le]

def avsSharpB (p : ℕ) (ε : ℝ) :=
  max 8 (Real.log (max (576*(p:ℝ)^2) ((3/2)/(ε*Real.log p))) / Real.log (3/2))

def avsSharpQ (p : ℕ) (ε : ℝ) :=
  max (3*p) (max (4999999/(2*p)+1)
    (⌊(p:ℝ)^(avsSharpB p ε) / (7*p)⌋₊ + 1))

private theorem threshold {C a : ℝ} (h : 0 < C) :
    Real.log C / Real.log (3/2) ≤ a → C*((2:ℝ)/3)^a ≤ 1 := by
  intro k
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  have e : C ≤ ((3:ℝ)/2)^a := by
    rw [← Real.log_le_log_iff h (by positivity), Real.log_rpow (by norm_num : (0:ℝ)<3/2)]
    exact (div_le_iff₀ lp).mp k
  have t := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ ((2:ℝ)/3)^a)
  rw [← Real.mul_rpow (by norm_num) (by norm_num),
    show (3:ℝ)/2*(2/3)=1 by norm_num,Real.one_rpow] at t
  exact t

/-- The smaller explicit prime cutoff. It tests the score at B directly
and returns the same two-term error and user-specified accuracy. -/
theorem avsSharp (hp : p.Prime) (pg : 3 ≤ p) {ε : ℝ} (he : 0 < ε)
    (hq : q.Prime) (large : avsSharpQ p ε ≤ q) :
    let b := Real.log (8*(p:ℝ)*q) / Real.log p
    ∃ v : ℝ, avsSharpB p ε < v ∧ 0 < v ∧ nScore v (2*(p*q)) = 1 ∧
      (∀ t : ℝ, 0 < t → nScore t (2*(p*q)) = 1 → t = v) ∧
      0 < b-v ∧ b-v < ε ∧ b-v ≤ 18*((2:ℝ)/3)^b ∧
      |v - (b - (2/3*((2:ℝ)/3)^b + 5/2*((1:ℝ)/2)^b)/Real.log p)| ≤
        675*(p:ℝ)^2*((4:ℝ)/9)^b/Real.log p := by
  intro b
  let B := avsSharpB p ε
  let C := max (576*(p:ℝ)^2) ((3/2)/(ε*Real.log p))
  have pr : (3:ℝ) ≤ p := by exact_mod_cast pg
  have pp : 0 < (p:ℝ) := by linarith
  have lp := Real.log_pos (show 1 < (p:ℝ) by linarith)
  have cp : 0 < C := lt_of_lt_of_le (by positivity : 0 < 576*(p:ℝ)^2) (le_max_left _ _)
  have base : 8 ≤ B := le_max_left _ _
  have c : C*((2:ℝ)/3)^B ≤ 1 := threshold cp (le_max_right _ _)
  have s : 576*(p:ℝ)^2*((2:ℝ)/3)^B ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans c
  unfold avsSharpQ at large
  have far : 3*p ≤ q := by omega
  have sz : 5000000 ≤ 2*(p*q) := by
    have a : 4999999/(2*p) < q := by omega
    rw [Nat.div_lt_iff_lt_mul (by omega),mul_comm q, mul_assoc] at a
    omega
  have cut : (p:ℝ)^B/(7*p) < q :=
    (Nat.floor_lt (by positivity)).mp (by unfold B; omega)
  rw [div_lt_iff₀ (by positivity),mul_comm (q:ℝ)] at cut
  have win := avsScoreAt hp hq pg far sz (by linarith : 2 ≤ B) s cut.le
  obtain ⟨v,hv,tie,before,after,_⟩ := atShape hp hq pg (by omega) sz
  have high : B < v := by
    rcases lt_trichotomy B v with k|k|k
    · exact k
    · rw [k,tie] at win; linarith
    · exact False.elim ((after _ k).not_ge win.le)
  have strict := (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0:ℝ)<2/3) (by norm_num) high) cp).trans_le c
  have small : 576*(p:ℝ)^2*((2:ℝ)/3)^v < 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt strict
  have accuracy : (3/2)/(ε*Real.log p)*((2:ℝ)/3)^v < 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_lt strict
  rw [div_mul_eq_mul_div,div_lt_one (by positivity)] at accuracy
  have est := avsAccurate hp hq pg far (base.trans high.le) tie small
  obtain ⟨d,_,r,error⟩ := avsCorrection hp hq pg far (by linarith : 2 ≤ v) tie small
  refine ⟨v,high,by linarith,tie,?_,d,lt_of_mul_lt_mul_right (est.trans_lt accuracy) lp.le,r,error⟩
  intro t ht htie
  exact le_antisymm (le_of_not_gt fun gt => (after t gt).ne htie)
    (le_of_not_gt fun l => (before t ht l).ne' htie)

#print axioms avsAccurate
#print axioms avsSharp
end Pairing.Work.Growth
