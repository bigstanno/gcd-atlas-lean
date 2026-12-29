import Extra
import Degree
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

def power (i : ℕ) := Coef.j i ^ (-(5/4:ℝ))
lemma powSum : Summable power := by
  unfold power Coef.j
  simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (show -(5/4:ℝ)< -1 by norm_num))
def both (z : Pair) := pair z ^ (-(5/4:ℝ))
lemma bothSum : Summable both := by
  have h := powSum.mul_of_nonneg powSum (fun i => show 0≤power i by unfold power Coef.j;positivity)
    (fun i => show 0≤power i by unfold power Coef.j;positivity)
  exact h.congr fun z => (Real.mul_rpow (jp _).le (jp _).le).symm
def cost (z : Pair) := 4096*both z
def cap := ∑' z, cost z
def solo (i : ℕ) := 4096*power i
def cap1 := ∑' i,solo i
lemma envelope {x y b : ℝ} (hp : 0<p) (hx : 1≤x) (hy : 1≤y)
    (ha : 5/2≤a) (hu : a≤3) (big : (p:ℝ)≤max x y)
    (nb : 0≤b) (ub : b ≤ 16/(max x y)^2) :
    b^a ≤ sm a p * (4096*(x*y)^(-(5/4:ℝ))) := by
  let m := max x y
  have x0 : 0<x := by linarith
  have y0 : 0<y := by linarith
  have m1 : 1≤m := hx.trans (le_max_left _ _)
  have mp : 0<m := by linarith
  have ar : 0≤a := by linarith
  have z : (16:ℝ)^a ≤ 4096 := by
    convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤16) hu using 1
    norm_num
  have den : (p:ℝ)^a*(x*y)^(5/4:ℝ) ≤ (m^2)^a := by
    have s : x*y ≤ m^2 := by rw [pow_two];exact mul_le_mul (le_max_left _ _) (le_max_right _ _) y0.le mp.le
    rw [← Real.rpow_natCast_mul mp.le]
    calc
      _ ≤ m^a * (m^2)^(5/4:ℝ) := mul_le_mul (Real.rpow_le_rpow (by positivity) big ar)
        (Real.rpow_le_rpow (by positivity) s (by norm_num)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_natCast_mul mp.le,← Real.rpow_add mp]
        apply Real.rpow_le_rpow_of_exponent_le m1
        push_cast;linarith
  apply (Real.rpow_le_rpow nb ub ar).trans
  rw [Real.div_rpow (by norm_num) (by positivity),sm,Real.rpow_neg (by positivity : 0≤x*y)]
  have e := div_le_div₀ (by norm_num : (0:ℝ)≤4096) z (show 0<(p:ℝ)^a*(x*y)^(5/4:ℝ) by positivity) den
  apply e.trans
  exact le_of_eq (by rw [div_eq_mul_inv,mul_inv_rev]; ring)
lemma baseBound (z : Pair) : triB z ≤ 16/(max (Coef.j z.1) (Coef.j z.2))^2 := by
  have f := jp z.1
  have g := jp z.2
  have r := mul_le_mul (gu z.1) (gu z.2) (gp _).le (by norm_num)
  have k : (Nat.gcd (z.1+1) (z.2+1):ℝ)*max (Coef.j z.1) (Coef.j z.2) ≤ pair z := by
    unfold pair
    rcases le_total (Coef.j z.1) (Coef.j z.2) with h|h
    · rw [max_eq_right h]
      apply mul_le_mul_of_nonneg_right _ g.le
      unfold Coef.j;exact_mod_cast Nat.gcd_le_left _ (Nat.succ_pos z.1)
    rw [max_eq_left h,mul_comm]
    apply mul_le_mul_of_nonneg_left _ f.le
    unfold Coef.j;exact_mod_cast Nat.gcd_le_right _ (Nat.succ_pos z.2)
  have v := mul_le_mul r (pow_le_pow_left₀ (by positivity) k 2) (sq_nonneg _) (by norm_num)
  unfold triB colB link pair
  unfold pair at v
  field_simp
  linarith only [v]
lemma termId (a : ℝ) (i j : ℕ) :
    c a (i+1)*(w a (i+1) (j+1)*c a (j+1)) = Coef.off (i,j)*triB (i,j)^a := by
  have g := (colN.bp i).le
  have h := (colN.bp j).le
  have l : 0 ≤ link (i,j) := by unfold link pair Coef.j;positivity
  rw [cv,cv,w,triB,Real.mul_rpow (mul_nonneg g h) l,Real.mul_rpow g h]
  simp [kernel,one,Coef.off,link,pair,Coef.j]
  split <;> ring
lemma cutQ (hp : 0<p) (ha : 5/2≤a) (hu : a≤3) :
    0 ≤ val triB Coef.off a - Q a (c a) (box p) ∧
    val triB Coef.off a - Q a (c a) (box p) ≤ sm a p * cap := by
  let f := fun z => Coef.off z * triB z ^ a
  have eq : Q a (c a) (box p) = ∑ i ∈ range (2*p-1), ∑ j ∈ range (2*p-1), f (i,j) := by
    rw [Q,boxSum]
    apply sum_congr rfl
    intro i _
    rw [row,boxSum,mul_sum]
    exact sum_congr rfl fun j _ => termId _ _ _
  rw [eq]
  have g := (triN.summ (by linarith : 2≤a) hu).hasSum.sub (finiteBox f (2*p-1))
  have s : Summable cost := bothSum.mul_left _
  suffices e : ∀ z, 0 ≤ f z - (if window (2*p-1) z then f z else 0) ∧
      f z - (if window (2*p-1) z then f z else 0) ≤ sm a p * cost z by
    exact ⟨HasSum.nonneg (fun i => (e i).1) g,sub_nonneg.mp
      (HasSum.nonneg (fun i => sub_nonneg.mpr (e i).2) ((s.hasSum.mul_left (sm a p)).sub g))⟩
  intro z
  split
  · rw [sub_self];unfold cost both pair Coef.j sm;exact ⟨le_rfl,by positivity⟩
  next v =>
    rw [sub_zero]
    have big : (p:ℝ)≤max (Coef.j z.1) (Coef.j z.2) := by
      unfold Coef.j
      unfold window at v
      exact_mod_cast (by omega : p≤max (z.1+1) (z.2+1))
    exact ⟨mul_nonneg (triN.cp _) (Real.rpow_nonneg (triN.bp _).le _),
      (mul_le_of_le_one_left (Real.rpow_nonneg (triN.bp _).le _) (show Coef.off z≤1 by unfold Coef.off;split <;> norm_num)).trans
      (envelope hp (j1 _) (j1 _) ha hu big (triN.bp _).le (baseBound z))⟩
#print axioms cutQ
end Pairing.Work
