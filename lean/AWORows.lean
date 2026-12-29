import ATRDef
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2800000
variable {n p : ℕ}

private def awoSum (s : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range r, 1 / (((i:ℝ)+1)^s)

/-- Concavity of the complementary power, including the zero left endpoint. -/
private theorem awoTangent {s x y : ℝ} (hs : 0 < s) (su : s < 1) (hx : 0 < x)
    (hy : 0 ≤ y) :
    y^(1-s) ≤ x^(1-s) + (1-s)*(y-x)/x^s := by
  have h : -1 ≤ y/x-1 := by linarith only [div_nonneg hy hx.le]
  have w := rpow_one_add_le_one_add_mul_self h (sub_nonneg.mpr su.le) (sub_le_self 1 hs.le)
  rw [show 1+(y/x-1) = y/x by ring, Real.div_rpow hy hx.le, div_le_iff₀ (by positivity)] at w
  refine w.trans_eq ?_
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp

private theorem awoSumLo {s : ℝ} (hs : 0 < s) (su : s < 1) (r : ℕ) :
    ((r:ℝ)+1)^(1-s)-1 ≤ (1-s)*awoSum s r := by
  induction r with
  | zero => simp [awoSum]
  | succ r ih =>
    have h := awoTangent hs su (show 0 < (r:ℝ)+1 by positivity)
      (show 0 ≤ (r:ℝ)+1+1 by positivity)
    rw [show (r:ℝ)+1+1-(r+1) = 1 by ring, div_eq_mul_inv] at h
    unfold awoSum at ih ⊢
    rw [sum_range_succ, Nat.cast_succ, one_div]
    linarith only [h,ih]

private theorem awoQRow (n : ℕ) (f : ℕ → ℝ) :
    ahQ n f = ∑ i ∈ range (n-1), f i *
      (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j) := by
  unfold ahQ Study03.pairs
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [eq_comm]


private theorem awoVecSum (hn : 1 ≤ n) :
    4*((n:ℝ)^(1/4:ℝ)-1) ≤ ∑ i ∈ range (n-1), alhVec i := by
  have b := awoSumLo (by norm_num : (0:ℝ)<3/4) (by norm_num) (n-1)
  rw [← Nat.cast_add_one,Nat.sub_add_cancel hn, show 1-3/4=(1/4:ℝ) by norm_num] at b
  change 4*((n:ℝ)^(1/4:ℝ)-1) ≤ awoSum (3/4) (n-1)
  linarith only [b]

private theorem awoRow (f : ℕ → ℝ) {w : ℝ} (t : 1 ≤ w)
    (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 1)
    (sum : w ≤ ∑ i ∈ range (n-1), f i) :
    w*(w-1) ≤ ahQ n f := by
  rw [awoQRow]
  refine (mul_le_mul_of_nonneg_right sum (sub_nonneg.mpr t)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left ?_ (lo i)
  have eq : (∑ j ∈ range (n-1), if j=i then (0:ℝ) else f j) =
      (∑ j ∈ range (n-1), f j) - f i := by
    rw [← sum_erase_eq_sub hi']
    rw [← sum_erase_add _ (fun j => if j=i then (0:ℝ) else f j) hi']
    simp only [ite_true,add_zero]
    exact sum_congr rfl (fun j hj => ite_eq_right (mem_erase.mp hj).1)
  rw [eq]
  exact sub_le_sub sum (hi i)


private theorem awoFLo (n i : ℕ) : 0 ≤ atrF n i := by
  unfold atrF
  positivity

private theorem awoFHi (n i : ℕ) : atrF n i ≤ 1 := by
  have h : (Nat.gcd (i+1) n:ℝ) ≤ (i:ℝ)+1 := by
    exact_mod_cast Nat.gcd_le_left n (Nat.succ_pos i)
  unfold atrF
  refine (Real.rpow_le_rpow (by positivity) (div_le_one_of_le₀ h (by positivity))
    (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
  rw [Real.one_rpow]

private theorem awoELo (n i : ℕ) : 0 ≤ atrE n i := by
  unfold atrE
  split
  · exact awoFLo n i
  · exact le_rfl

private theorem awoEHi (n i : ℕ) : atrE n i ≤ 1 := by
  unfold atrE
  split
  · exact awoFHi n i
  · norm_num

private theorem awoEvenGcd (p i : ℕ) (ev : 2 ∣ i+1) :
    (2:ℝ) ≤ Nat.gcd (i+1) (2*p) := by
  exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos i))
    (Nat.dvd_gcd ev (dvd_mul_right 2 p))

/-- For even labels the base vector is at most 0.595 times the true row.
Only the remaining 0.405 may be credited again. -/
private theorem awoCredit (p i : ℕ) :
    alhVec i + (405/1000)*atrE (2*p) i ≤ atrF (2*p) i := by
  have t : alhVec i = (1/((i:ℝ)+1))^(3/4:ℝ) := by
    rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,alhVec]
  rw [t,atrE]
  split
  next ev =>
    have c : (1/2:ℝ)^(3/4:ℝ) ≤ 595/1000 := by
      apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ (1/2:ℝ)^(3/4:ℝ))
        (by norm_num : (0:ℝ) ≤ 595/1000) (by decide : (4:ℕ) ≠ 0)).mp
      rw [← Real.rpow_mul_natCast (by norm_num), show (3/4:ℝ)*(↑(4:ℕ):ℝ)=(3:ℕ) by norm_num,
        Real.rpow_natCast]
      norm_num
    have h : 1/((i:ℝ)+1) ≤ (1/2:ℝ)*((Nat.gcd (i+1) (2*p):ℝ)/((i:ℝ)+1)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [awoEvenGcd p i ev]) (by positivity)
    have l := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 3/4)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at l
    change _ ≤ (1/2:ℝ)^(3/4:ℝ)*atrF (2*p) i at l
    linarith only [l,mul_le_mul_of_nonneg_right c (awoFLo (2*p) i)]
  next =>
    rw [mul_zero,add_zero,atrF]
    have g : (1:ℝ) ≤ Nat.gcd (i+1) (2*p) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left (2*p) (Nat.succ_pos i)
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right g (by positivity)) (by norm_num)

private theorem awoEvenSum (p : ℕ) :
    (∑ i ∈ range (p-1), alhVec i) ≤ ∑ i ∈ range (2*p-1), atrE (2*p) i := by
  let f (i : ℕ) := 2*i+1
  have inj : Function.Injective f := by
    intro i j eq
    unfold f at eq
    omega
  have sub : (range (p-1)).image f ⊆ range (2*p-1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    rw [mem_range] at hi ⊢
    unfold f
    omega
  refine sum_le_sum_of_injOn f inj.injOn sub ?_ (fun i _ _ => awoELo _ _)
  intro i _
  have ev : 2 ∣ f i+1 := ⟨i+1,by unfold f; omega⟩
  have u := awoEvenGcd p (f i) ev
  have t : alhVec i = (1/((i:ℝ)+1))^(3/4:ℝ) := by
    rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,alhVec]
  rw [atrE,ite_eq_left ev,atrF,t]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [show (f i:ℝ)+1 = 2*((i:ℝ)+1) by unfold f; push_cast; ring]
  refine le_trans (b := 2 / (2*((i:ℝ)+1))) ?_ (div_le_div_of_nonneg_right u (by positivity))
  exact le_of_eq (by field_simp)

/-- At the odd label p the true vector has unit weight. Its base
contribution is at most 1/5, and there is no even-label credit. -/
private theorem awoPrime (hp : p.Prime) (pg : 11 ≤ p) :
    alhVec (p-1) + (405/1000)*atrE (2*p) (p-1) + 4/5 ≤ atrF (2*p) (p-1) := by
  have odd : ¬2 ∣ p := (hp.odd_of_ne_two (by omega)).not_two_dvd_nat
  have pr : (11:ℝ) ≤ p := by exact_mod_cast pg
  have pp : 0 < (p:ℝ) := by linarith
  have h : (5:ℝ) ≤ (p:ℝ)^(3/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 5)
      (by positivity : 0 ≤ (p:ℝ)^(3/4:ℝ)) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast pp.le,show (3/4:ℝ)*(↑(4:ℕ):ℝ)=(3:ℕ) by norm_num,
      Real.rpow_natCast]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11) pr 3)
  rw [atrE,atrF,alhVec,← Nat.cast_add_one,Nat.sub_add_cancel (by omega : 1 ≤ p),
    ite_eq_right odd,Nat.gcd_eq_left (dvd_mul_left _ _),div_self pp.ne',Real.one_rpow]
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5) h
  linarith only [t]

/-- An endpoint lower bound for all q-multiples plus a second term for
even-even pairs. Each sum excludes the diagonal. -/
theorem awoRows (hp : p.Prime) (pg : 11 ≤ p) :
    let u := (↑(2*p:ℕ):ℝ)^(1/4:ℝ)
    let e := 4*(84/100*u-1)
    let l := 4*(u-1)+405/1000*e+4/5
    l*(l-1)+68/100*e*(e-1) ≤
      ahQ (2*p) (atrF (2*p)) + 68/100*ahQ (2*p) (atrE (2*p)) := by
  intro u e l
  have np : (0:ℝ) < ↑(2*p:ℕ) := by positivity
  have up : 0 ≤ u := by unfold u; positivity
  have lb : 2 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 2) up (by decide : (4:ℕ) ≠ 0)).mp
    unfold u
    rw [← Real.rpow_mul_natCast np.le,show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    exact_mod_cast (show 2^4 ≤ 2*p by omega)
  have eb : 1 ≤ e := by unfold e; linarith only [lb]
  have ll : 1 ≤ l := by unfold l; linarith only [lb,eb]
  have root : 84/100*u ≤ (p:ℝ)^(1/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 84/100*u)
      (by positivity : (0:ℝ) ≤ (p:ℝ)^(1/4:ℝ)) (by decide : (4:ℕ) ≠ 0)).mp
    unfold u
    rw [mul_pow,← Real.rpow_mul_natCast np.le,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one,Real.rpow_one]
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) p]
  have es : e ≤ ∑ i ∈ range (2*p-1), atrE (2*p) i := by
    refine le_trans ?_ ((awoVecSum (by omega : 1 ≤ p)).trans (awoEvenSum p))
    unfold e
    linarith only [root]
  have ls : l ≤ ∑ i ∈ range (2*p-1), atrF (2*p) i := by
    have s : 4*(u-1) ≤ ∑ i ∈ range (2*p-1), alhVec i := awoVecSum (by omega)
    refine (add_le_add (add_le_add s (mul_le_mul_of_nonneg_left es (by norm_num : (0:ℝ) ≤ 405/1000))) (le_refl (4/5:ℝ))).trans ?_
    rw [mul_sum,← sum_add_distrib]
    have h : p-1 ∈ range (2*p-1) := mem_range.mpr (by omega)
    rw [← sum_erase_add _ _ h,← sum_erase_add _ (atrF (2*p)) h,add_assoc]
    exact add_le_add (sum_le_sum (fun i _ => awoCredit p i)) (awoPrime hp pg)
  rw [mul_assoc (68/100:ℝ) e (e-1)]
  exact add_le_add (awoRow _ ll (awoFLo _) (awoFHi _) ls)
    (mul_le_mul_of_nonneg_left (awoRow _ eb (awoELo _) (awoEHi _) es) (by norm_num))

#print axioms awoRows
end Pairing.Work.Growth
