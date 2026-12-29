import ALBox
import ALMinor
import ALPass
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

variable {l r : alTab}

def alFactor (l r : alTab) : ℝ := (l.k:ℝ)^2 * (r.k:ℝ)^2 * (alD:ℝ)^5

theorem alTimePow (h : alValid n l = true) :
    (l.b:ℝ)^2 * alTime l ^2 = (l.k:ℝ)^2 := by
  simp only [alValid,Bool.and_eq_true,decide_eq_true_eq] at h
  have t := h.2.1
  unfold alTime
  field_simp

theorem alInterval (hn : 4 ≤ n) (hd : 1 ≤ d) (hi : d ≤ n-1)
    (lv : alValid n l = true) (rv : alValid n r = true)
    (lo : alTime l ≤ a) (up : a ≤ alTime r) :
    a^2*((alLP n d l r:ℝ)-alHN n d l r) ≤ alFactor l r * (alP n d a - alN n d a) := by
  have t := alRp hn hd (alTimePos lv) lo
  have u := alRp hn hd ((alTimePos lv).trans_le lo) up
  have h₁ : a^2*(alLoP n d l:ℝ) ≤ (alD:ℝ)^5 * (alTime l^2 * alP n d a) := by
    apply (mul_le_mul_of_nonneg_left (alBox hn hd hi lv).1 (sq_nonneg a)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left t.1.2.2 (by positivity)
  have h₂ : (alD:ℝ)^5 * (alTime r^2 * alN n d a) ≤ a^2*(alHiN n d r:ℝ) := by
    apply (mul_le_mul_of_nonneg_left u.2.2.2 (by positivity : 0 ≤ (alD:ℝ)^5)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (alBox hn hd hi rv).2 (sq_nonneg a)
  rw [mul_sub,mul_sub]
  unfold alLP alHN alFactor
  push_cast
  apply sub_le_sub
  · have z := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (l.b:ℝ)^2*(r.k:ℝ)^2)
    have w := congrArg (fun y : ℝ => y*(r.k:ℝ)^2 * (alD:ℝ)^5 * alP n d a) (alTimePow lv)
    linarith only [z,w]
  · have z := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (l.k:ℝ)^2*(r.b:ℝ)^2)
    have w := congrArg (fun y : ℝ => (l.k:ℝ)^2*y * (alD:ℝ)^5 * alN n d a) (alTimePow rv)
    linarith only [z,w]

#print axioms alInterval
end Pairing.Work.Growth
