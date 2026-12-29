import ASMScalar
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2100000
variable {n p q : ℕ} {a : ℝ}

private theorem asmGap (size : 3000 ≤ n) (ap : 0 < a) (au : 2*a < 1) :
    (n:ℝ)^2 * (1-2*a)^2 ≤ ahPop n * (1-a)^4 * (1-(1-asdWeight a^2)) := by
  let v := (1-2*a)/(1-a)^2
  have ua : 0 < 1-a := by linarith
  have vu : v ≤ 1 := by
    unfold v
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg a]
  refine amGap size au ap.le le_rfl vu (by linarith only [sq_nonneg (asdWeight a)]) ?_ ?_
  · unfold v
    rw [div_mul_cancel₀ _ (by positivity)]
  · change v^2 ≤ (999/1000)*(1-(1-((1000501/1000000)*v)^2))
    linarith only [sq_nonneg v]

/-- The first 813 groups have positive lower representatives. The d=1
group alone covers the aggregate possible losses beyond 813. -/
theorem asmMiddle (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 2/5) :
    1 < nScore a (2*(p*q)) := by
  let x := 4/5-2*a
  have xp : 0 ≤ x := by unfold x; linarith
  have xu : x ≤ 1/20 := by unfold x; linarith
  have ap : 0 < a := by linarith
  have au : 2*a < 1 := by linarith
  have sizeR : (10:ℝ)^7 ≤ ((2*(p*q):ℕ):ℝ) := by exact_mod_cast size
  have root : 25*(1+14*x) ≤ ((2*(p*q):ℕ):ℝ)^(1-2*a) := by
    have h := asmPower (m:=14) xp (rfl : x = 4/5-2*a)
      ((by norm_num : (3:ℝ)^14 ≤ 10^7).trans sizeR) (by norm_num : (0:ℝ) ≤ 25)
      ((by norm_num : (25:ℝ)^5 ≤ 10^7).trans sizeR)
    push_cast at h ⊢
    exact h
  have first := asmFirst hp hq pg le size ap au
    (by positivity : 0 ≤ 846/1000+x) (by linarith only [xu]) (asmRate hi)
    (by linarith only [xu] : 0 ≤ 137/100-(609/1000)*x)
    (asmBase ap xp xu rfl) root (asmRowMargin xp xu rfl)
  have y : 38/10*(1+6*x) ≤ ((813:ℕ):ℝ)^(1-2*a) := by
    have h := asmPower (m:=6) xp (rfl : x = 4/5-2*a)
      (by norm_num : (3:ℝ)^6 ≤ 813) (by norm_num : (0:ℝ) ≤ 38/10) (by norm_num)
    push_cast at h ⊢
    exact h
  have tp := sub_pos.mpr au
  have tail : 1 / ((1-2*a)*((813:ℕ):ℝ)^(1-2*a)) ≤ 1 / ((1-2*a)*(38/10*(1+6*x))) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left y tp.le)
  have zone := asdWideZone hp hq pg le lo hi
  have cu : 1-asdWeight a^2 ≤ 1 := by linarith only [sq_nonneg (asdWeight a)]
  have lead := amLead (by omega : 4 ≤ 2*(p*q)) ap au (asmGap (by omega) ap au)
  exact asmMiddleScore (by omega) ap au lead first cu (by decide : 1 ≤ 813)
    (by omega) (fun d hd _ => zone d hd (by omega)) tail
    (by linarith only [asmMargin xp (rfl : x = 4/5-2*a)])

#print axioms asmMiddle
end Pairing.Work.Growth
