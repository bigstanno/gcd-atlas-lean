import ATRDef
import ATNNull
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
variable {n p : ℕ}

/-- Lower weights in hundredths. Denominators above nine may be discarded.
The exact fourth-power check below certifies every individual entry. -/
private def awoF (n i : ℕ) : ℕ :=
  match (i+1) / Nat.gcd (i+1) n with
  | 1 => 100
  | 2 => 59
  | 3 => 43
  | 4 => 35
  | 5 => 29
  | 6 => 26
  | 7 => 23
  | 8 => 21
  | 9 => 19
  | _ => 0

private def awoE (n i : ℕ) := if 2 ∣ i+1 then awoF n i else 0

private def awoQ (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (n-1), ∑ j ∈ range (n-1), if i=j then 0 else f i * f j

private def awoMix (n : ℕ) := 100*awoQ n (awoF n) + 68*awoQ n (awoE n)

private theorem awoFBound
    (h : ∀ i : Fin (n-1), awoF n i ^ 4 * (i.val+1)^3 ≤ 100^4 * Nat.gcd (i.val+1) n ^ 3)
    (i : ℕ) (hi : i ∈ range (n-1)) :
    (awoF n i:ℝ) / 100 ≤ atrF n i := by
  unfold atrF
  apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ (awoF n i:ℝ)/100)
    (by positivity : 0 ≤ ((Nat.gcd (i+1) n:ℝ)/((i:ℝ)+1))^(3/4:ℝ))
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity),
    show (3/4:ℝ)*(↑(4:ℕ):ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,div_pow,div_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((100:ℝ)^4)]
  exact_mod_cast h ⟨i,mem_range.mp hi⟩

private theorem awoQBound (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ i ∈ range (n-1), (f i:ℝ) / 100 ≤ g i) :
    (awoQ n f : ℝ) ≤ 10000 * ahQ n g := by
  unfold awoQ ahQ Study03.pairs
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  by_cases eq : i=j
  · simp [eq]
  rw [ite_eq_right eq,ite_eq_right eq,Nat.cast_mul]
  have u := mul_le_mul (h i hi) (h j hj) (by positivity)
    (le_trans (by positivity) (h i hi))
  linarith only [u]

private theorem awoCmp
    (h : ∀ i : Fin (n-1), awoF n i ^ 4 * (i.val+1)^3 ≤ 100^4 * Nat.gcd (i.val+1) n ^ 3)
    (t : 2180000000^4 * n^3 ≤ (515*awoMix n)^4) :
    let u := (n:ℝ)^(1/4:ℝ)
    (109/5)*u^3 ≤ (515/100)*(ahQ n (atrF n) + 68/100*ahQ n (atrE n)) := by
  intro u
  have b : (2180000000:ℝ)*u^3 ≤ 515*(awoMix n:ℝ) := by
    have nn : 0 ≤ u := by unfold u; positivity
    apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 2180000000*u^3)
      (by positivity : (0:ℝ) ≤ 515*(awoMix n:ℝ)) (by decide : (4:ℕ) ≠ 0)).mp
    have root : u^4 = n := by
      unfold u
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    rw [mul_pow,← pow_mul u,mul_comm (3:ℕ) 4,pow_mul u,root]
    exact_mod_cast t
  have f := awoQBound (awoF n) (atrF n) (awoFBound h)
  have e := awoQBound (n:=n) (awoE n) (atrE n) (by
    intro i hi
    unfold awoE atrE
    split
    · exact awoFBound h i hi
    · norm_num)
  unfold awoMix at b
  push_cast at b
  linarith only [b,f,e]

theorem awoEndpoints (hp : p.Prime) (pg : 5 ≤ p) (sm : p < 11) :
    let u := (↑(2*p:ℕ):ℝ)^(1/4:ℝ)
    (109/5)*u^3 ≤ (515/100)*(ahQ (2*p) (atrF (2*p)) + 68/100*ahQ (2*p) (atrE (2*p))) := by
  have pos : p = 5 ∨ p = 7 := by
    revert hp
    interval_cases p <;> decide +kernel
  rcases pos with rfl|rfl
  all_goals exact awoCmp (by decide +kernel) (by decide +kernel)

/-- Two small-prime endpoint certificates suffice on the whole band,
since x^t/(y^2)^t decreases in a when x ≥ y^2. -/
theorem awoSmall {p : ℕ} {x a : ℝ} (hp : p.Prime) (pg : 5 ≤ p) (sm : p < 11)
    (big : 500000 ≤ x) (lo : 3/8 ≤ a) (_hi : a ≤ 1/2) :
    let y := (↑(2*p:ℕ):ℝ)
    let u := y^(1/4:ℝ)
    atnFactor p*x^(1-3*a) ≤ (y^2)^(1-3*a)*
      ((ahQ (2*p) (atrF (2*p))+68/100*ahQ (2*p) (atrE (2*p)))/u^2) := by
  intro y u
  have yp : 0 < y := by unfold y; exact_mod_cast (show 0 < 2*p by omega)
  have xp : 0 < x := by linarith
  have up : 0 < u := by unfold u; positivity
  let t := 1-3*a
  have t0 : t ≤ -(1/8:ℝ) := by unfold t; linarith
  have sp : 0 < y^2 := by positivity
  let budget := (ahQ (2*p) (atrF (2*p))+68/100*ahQ (2*p) (atrE (2*p)))/u^2
  change atnFactor p*x^t ≤ (y^2)^t * budget
  have bound : y^2 ≤ x := by
    have yt : y ≤ 20 := by unfold y; exact_mod_cast (show 2*p ≤ 20 by omega)
    linarith only [pow_le_pow_left₀ yp.le yt 2,big]
  have cmp := Real.rpow_le_rpow_of_exponent_le ((one_le_div sp).mpr bound) t0
  rw [Real.div_rpow xp.le sp.le, Real.rpow_neg (div_pos xp sp).le,Real.div_rpow xp.le sp.le,
      show (y^2)^(1/8:ℝ)=u by
        unfold u
        rw [← Real.rpow_natCast_mul yp.le,show (↑(2:ℕ):ℝ)*(1/8:ℝ)=1/4 by norm_num]] at cmp
  have z : 515/100 ≤ x^(1/8:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 515/100)
      (by positivity : 0 ≤ x^(1/8:ℝ)) (by decide : (8:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast xp.le,show (1/8:ℝ)*(↑(8:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    linarith
  have b : (109/5)*(u/(515/100)) ≤ budget := by
    unfold budget
    rw [le_div_iff₀ (by positivity : 0 < u^2)]
    linarith only [show (109/5)*u^3 ≤ (515/100)*(ahQ (2*p) (atrF (2*p))+68/100*ahQ (2*p) (atrE (2*p))) from awoEndpoints hp pg sm]
  rw [inv_div] at cmp
  have cb : x^t / (y^2)^t ≤ u/(515/100) := cmp.trans (div_le_div_of_nonneg_left up.le (by norm_num) z)
  rw [div_le_iff₀ (by positivity)] at cb
  have fac : atnFactor p ≤ 109/5 := by unfold atnFactor; split <;> norm_num
  refine (mul_le_mul_of_nonneg_right fac (show 0 ≤ x^t by positivity)).trans ?_
  linarith only [cb,mul_le_mul_of_nonneg_left b (show 0 ≤ (y^2)^t by positivity)]

#print axioms awoEndpoints
#print axioms awoSmall
end Pairing.Work.Growth
