import AVSEscape
import AVSV
import AVSLog
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

def avsCenter (p q : ℕ) : ℝ := Real.log (8*(p:ℝ)*q) / Real.log p

private theorem finiteLoss (hq : q.Prime) (pg : 3 ≤ p)
    (ha : 2 ≤ a) (sign : a < avsCenter p q) :
    1/(↑(2*(p*q):ℕ):ℝ) ≤ 4*((4:ℝ)/9)^a := by
  have pr : (3:ℝ) ≤ p := by exact_mod_cast pg
  have pp : 0 < (p:ℝ) := by linarith
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have lp := Real.log_pos (show 1 < (p:ℝ) by linarith)
  have bound : (p:ℝ)^a < 8*(p:ℝ)*q := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow pp]
    exact (lt_div_iff₀ lp).mp sign
  have small : 1/(p:ℝ) ≤ 4/9 := by rw [div_le_div_iff₀ pp (by norm_num)]; linarith
  have r := Real.rpow_le_rpow (by positivity) small (show 0 ≤ a by linarith)
  rw [Real.div_rpow (by norm_num) pp.le,Real.one_rpow] at r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ)≤4))
  have np : 0 < (↑(2*(p*q):ℕ):ℝ) := by push_cast; positivity
  rw [← mul_div_assoc,div_le_div_iff₀ np (by positivity)]
  push_cast
  linarith only [bound]

/-- The logarithmic displacement at the measured tie. The two retained
geometric terms here still use the actual exponent. -/
theorem avsAt (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (far : 3*p ≤ q)
    (ha : 2 ≤ a) (tie : nScore a (2*(p*q)) = 1)
    (small : 576 * (p:ℝ)^2 * ((2:ℝ)/3)^a < 1) :
    let d := (avsCenter p q - a) * Real.log p
    0 < d ∧ d ≤ 6*((2:ℝ)/3)^a ∧
      |d - (2/3*((2:ℝ)/3)^a + 5/2*((1:ℝ)/2)^a)| ≤
        (288*(p:ℝ)^2 + 60)*((4:ℝ)/9)^a := by
  intro d
  have lt : p < q := by omega
  have pr : (3:ℝ) ≤ p := by exact_mod_cast pg
  have lp := Real.log_pos (show 1 < (p:ℝ) by linarith)
  have h1 : 1 ≤ a := by linarith
  have n6 : 6 ≤ 2*(p*q) := by have := Nat.le_mul_of_pos_right p hq.pos; omega
  have nr : (6:ℝ) ≤ (↑(2*(p*q):ℕ):ℝ) := by exact_mod_cast n6
  have np : 0 < (↑(2*(p*q):ℕ):ℝ) := by linarith
  have sign : a < avsCenter p q := avsSignAt hp hq pg (by omega) ha tie small
  have price := finiteLoss hq pg ha sign
  have x := avsX hp hq pg (by omega) h1
  have v := avsV hp hq pg far h1
  have u : 1 ≤ auU p q a := (auoSharp (show 4 ≤ 2*(p*q) by omega) (even_two_mul _) ha).1
  have e : |auU p q a - (1+2/3*((2:ℝ)/3)^a + 1/2*((1:ℝ)/2)^a)| ≤ 46*((4:ℝ)/9)^a := by
    refine (avsOld n6 (even_two_mul _) h1).trans ?_
    simp only [div_eq_mul_inv] at price ⊢
    linarith only [price]
  have f : 1/2 ≤ 1-1/(↑(2*(p*q):ℕ):ℝ) := by
    rw [le_sub_comm,div_le_iff₀ np]
    linarith
  have f' : 1-1/(↑(2*(p*q):ℕ):ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have f'' : 1-(1-1/(↑(2*(p*q):ℕ):ℝ)) ≤ 4*((4:ℝ)/9)^a := by linarith only [price]
  have eq : d = -Real.log (auS p q a / 8 / (auU p q a * (auV p q a / 2)) *
      (1-1/(↑(2*(p*q):ℕ):ℝ))) := by
    have h : a - avsCenter p q = Real.log (auRatio p q a) / Real.log p :=
      auCenter hp hq pg lt ha tie
    have k := (eq_div_iff lp.ne').mp h
    have r : auRatio p q a = auS p q a / 8 / (auU p q a * (auV p q a / 2)) *
        (1-1/(↑(2*(p*q):ℕ):ℝ)) := by
      unfold auRatio
      congr 1
      simp only [div_eq_mul_inv,mul_inv]
      ring
    unfold d
    rw [← r,← k]
    ring
  refine ⟨mul_pos (sub_pos.mpr sign) lp,?_⟩
  rw [avsSquare] at x e v f'' ⊢
  rw [eq]
  exact avsLogEstimate pr (by positivity) (by positivity)
    (Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)) small
    x.1 x.2 u e v.1 v.2 f f' f''

#print axioms avsAt
end Pairing.Work.Growth
