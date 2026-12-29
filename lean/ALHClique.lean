import AKMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {p q n : ℕ} {a : ℝ} {K : Finset ℕ}

private theorem alhLeg (pg : 3 ≤ p) (hq : 0 < q) (ha : 0 < a)
    (i : Fin (2*(p*q)-1)) (u : q ∣ i.val+1) :
    (q:ℝ)^(2*a) / (Arrival.size i * (↑(2*(p*q):ℕ):ℝ))^a ≤ Arrival.kernel a i (2*(p*q)-1) := by
  have eq : 2*(p*q)-1+1 = 2*(p*q) := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have sp := mul_pos (Arrival.sizePos i) (Arrival.sizePos (2*(p*q)-1))
  rw [Halves.power, Study03.kernelValue, Real.div_rpow (by positivity) sp.le,
      ← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat,← Arrival.castSize (2*(p*q)-1),eq]
  have lower : q ≤ Nat.gcd (i.val+1) (2*(p*q)) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
      (Nat.dvd_gcd u ⟨2*p, by ring⟩)
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast lower) (by positivity)) (by have := Arrival.sizePos i; positivity)

private theorem alhPowers {x y r t : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (ht : 0 < t)
    (rx : r ≤ x) (tx : t ≤ x) (lo : 3/8 ≤ a) :
    ((x^(6*a))⁻¹)*((x/r)^(3/4:ℝ)*(x/t)^(3/4:ℝ)) ≤
      y^(2*a)/(r*y*(t*y))^a *
      ((y^(2*a)/(r*y*(x*y))^a)*(y^(2*a)/(t*y*(x*y))^a)) := by
  have l := Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).mpr rx)
    (show (3/4:ℝ) ≤ 2*a by linarith)
  have u := Real.rpow_le_rpow_of_exponent_le ((one_le_div ht).mpr tx)
    (show (3/4:ℝ) ≤ 2*a by linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul l u (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  rw [Real.div_rpow hx.le hr.le,Real.div_rpow hx.le ht.le,
    Real.mul_rpow (mul_pos hr hy).le (mul_pos ht hy).le,
    Real.mul_rpow (mul_pos hr hy).le (mul_pos hx hy).le,
    Real.mul_rpow (mul_pos ht hy).le (mul_pos hx hy).le]
  simp only [Real.mul_rpow hr.le hy.le,Real.mul_rpow ht.le hy.le,Real.mul_rpow hx.le hy.le]
  rw [show (6:ℝ)*a=a*↑(6:ℕ) by norm_num; ring,show (2:ℝ)*a=a*↑(2:ℕ) by norm_num; ring]
  simp only [Real.rpow_mul_natCast hx.le,Real.rpow_mul_natCast hy.le,Real.rpow_mul_natCast hr.le,
    Real.rpow_mul_natCast ht.le]
  field_simp
private theorem alhObsNonneg (n : ℕ) (ha : 0 < a) (ks : K ⊆ Icc 1 (n-1))
    (k : Fin (n-1) × Fin (n-1)) : 0 ≤ akWeight K a k * aeV a k := by
  have h (i : ℕ) : 0 < Arrival.kernel a i (n-1) := by
    rw [Halves.power]
    exact Real.rpow_pos_of_pos (Study03.kn _ _) _
  have t := akMono ha ks (empty_subset _) k
  simp only [akWeight,sum_empty] at t
  exact mul_nonneg t (mul_pos (h _) (h _)).le

/-- Any block containing 1 and q sees the entire family of q-multiples. -/
theorem alhClique (ks : K ⊆ Icc 1 (2*(p*q)-1)) (prime : q.Prime) (one : 1 ∈ K) (inc : q ∈ K)
    (pg : 3 ≤ p) (le : p ≤ q) (lo : 3/8 ≤ a) :
    let n := 2*(p*q)
    let s := acPairs (n-1)
    (((↑(2*p:ℕ):ℝ)^(6*a))⁻¹) * ahQ (2*p) (ahPower (2*p) (3/4)) ≤
      ∑ k ∈ s, akWeight K a k * aeV a k := by
  intro n s
  have ha : 0 < a := by linarith
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  let f (i : Fin (2*p-1)) : Fin (n-1) := ⟨afIndex q i, (afIndexLt hq).mpr i.isLt⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : afIndex q i = afIndex q j := congrArg Fin.val h
    exact Fin.ext ((afIndexDiv hq i).symm.trans ((congrArg (· / q) e).trans (afIndexDiv hq j)))
  have dv (i : Fin (2*p-1)) : q ∣ (f i).val+1 := by
    change q ∣ afIndex q i+1
    rw [afIndexEq hq]
    exact dvd_mul_left _ _
  let F (k : Fin (2*p-1) × Fin (2*p-1)) := (f k.1, f k.2)
  have injF : Function.Injective F := fun _ _ h =>
    Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  have sub : (acPairs (2*p-1)).image F ⊆ s := by
    intro k h
    obtain ⟨ij,hij,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,inj.ne (mem_filter.mp hij).2⟩
  rw [ahQFin,mul_sum]
  refine sum_le_sum_of_injOn F injF.injOn sub ?_ (fun k _ _ => alhObsNonneg n ha ks k)
  intro k _
  let u := f k.1
  let v := f k.2
  have w := akCommon ha ks prime one inc (u,v) (dv _) (dv _)
  have l := alhLeg pg hq ha u (dv _)
  have r := alhLeg pg hq ha v (dv _)
  have wp := Arrival.sizePos u
  have vp := Arrival.sizePos v
  have lp : 0 ≤ (q:ℝ)^(2*a)/(Arrival.size u * (↑(2*(p*q):ℕ):ℝ))^a := by positivity
  have rp : 0 ≤ (q:ℝ)^(2*a)/(Arrival.size v * (↑(2*(p*q):ℕ):ℝ))^a := by positivity
  have t := mul_le_mul l r rp (lp.trans l)
  refine le_trans ?_ (mul_le_mul w t (mul_nonneg lp rp)
    ((show 0 ≤ (q:ℝ)^(2*a)/(Arrival.size u * Arrival.size v)^a by positivity).trans w))
  have fe (i : Fin (2*p-1)) : Arrival.size (f i) = ((i.val:ℝ)+1)*q := by
    rw [← Arrival.castSize]
    change (↑(afIndex q i + 1):ℝ) = _
    rw [afIndexEq hq,Nat.cast_mul, Nat.cast_add_one]
  have ub (i : Fin (2*p-1)) : (i.val:ℝ)+1 ≤ (↑(2*p:ℕ):ℝ) := by
    exact_mod_cast (show i.val+1 ≤ 2*p by omega)
  change _ ≤ _ / (Arrival.size (f k.1) * Arrival.size (f k.2))^a *
    ((_ / (Arrival.size (f k.1) * (↑(2*(p*q):ℕ):ℝ))^a) *
     (_ / (Arrival.size (f k.2) * (↑(2*(p*q):ℕ):ℝ))^a))
  rw [fe,fe,← Nat.mul_assoc 2 p q,Nat.cast_mul (2*p) q]
  exact alhPowers (by positivity) (by positivity) (by positivity) (by positivity) (ub _) (ub _) lo

#print axioms alhClique
end Pairing.Work.Growth
