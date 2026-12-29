import AUBFibre

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 900000
variable {p q : ℕ}

/-- Algebraic telescoping step for consecutive cube roots. The remainder
after clearing denominators is a square times a nonnegative quadratic. -/
private theorem aubStep {u v : ℝ} (pu : 0 < u) (pv : 0 < v) (h : v^3-u^3 = 1) :
    1/v^4 ≤ 3/u-3/v := by
  have r : 0 ≤ (v-u)^2*(3*v^2 + 2*u*v + u^2) := by positivity
  have le : u ≤ 3*v^4-3*u*v^3 := by
    calc
      u = u*(v^3-u^3) := by rw [h,mul_one]
      _ ≤ _ := by linarith only [r]
  field_simp
  linarith only [le]

private theorem aubCube {x : ℝ} (hx : 0 < x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx.le,show (1:ℝ)/3 * (↑(3:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one]

private theorem aubTail {M : ℕ} (hm : 1 ≤ M) :
    arH M (4/3) ≤ 4 - 3/(M:ℝ)^(1/3:ℝ) := by
  induction M, hm using Nat.le_induction with
  | base => norm_num [arH,ahPower]
  | succ M hm ih =>
    have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have np : (0:ℝ) < (M:ℝ)+1 := by positivity
    have gap : (((M:ℝ)+1)^(1/3:ℝ))^3 - ((M:ℝ)^(1/3:ℝ))^3 = 1 := by
      rw [aubCube np,aubCube mp]; ring
    have h := aubStep (by positivity) (by positivity) gap
    rw [← Real.rpow_mul_natCast np.le,show (1:ℝ)/3 * (↑(4:ℕ):ℝ) = 4/3 by norm_num] at h
    rw [arHSucc,Nat.cast_succ]
    linarith only [ih,h]

theorem aubHigh (hp : p.Prime) (hq : q.Prime) (M : ℕ) :
    aubSum (2*(p*q)) M (4/3) ≤ 32 := by
  refine (aubBound hp hq M (4/3)).trans ?_
  rcases M with _|m
  · norm_num [arH]
  have h := aubTail (M:=m+1) (by omega)
  have nn : 0 ≤ (3:ℝ)/(↑(m+1:ℕ):ℝ)^(1/3:ℝ) := by positivity
  linarith only [h,nn]

#print axioms aubLow
#print axioms aubHigh
end Pairing.Work.Growth
