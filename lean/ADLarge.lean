import ADOrder
import ADMargin
import ADLeg
import ADBox
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000
variable {p q : ℕ}

private theorem adInsert (a : ℕ) (s : Finset ℕ) :
    (∑ c ∈ insert a s, (c:ℝ)⁻¹) ≤ (a:ℝ)⁻¹ + ∑ c ∈ s, (c:ℝ)⁻¹ := by
  by_cases h : a ∈ s
  · rw [insert_eq_of_mem h]
    exact le_add_of_nonneg_left (by positivity)
  · exact (sum_insert h).le

theorem adTailUpper (p q : ℕ) : (∑ c ∈ adTail p q, (c:ℝ)⁻¹) ≤ adS p q := by
  unfold adTail
  refine (adInsert _ _).trans ?_
  refine (add_le_add le_rfl (adInsert _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (adInsert _ _))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (adInsert _ _)))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add le_rfl (adInsert _ _))))).trans ?_
  rw [sum_singleton]
  unfold adS
  push_cast
  simp only [mul_inv,one_div]
  exact le_of_eq (by ring)

theorem adTailLower (pg : 3 ≤ p) (le : p ≤ q) :
    ∀ c ∈ adTail p q, p ≤ c := by
  have h := Nat.le_mul_of_pos_right p (show 0 < q by omega)
  intro c hc
  simp only [adTail, mem_insert, mem_singleton] at hc
  omega

theorem adShuffle {x : ℝ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (hx : 0 < x) (hi : x ≤ 8 * (p:ℝ)^2) :
    let m := 2*(p*q)-1
    Study03.total (m:=m) (fun i j =>
      max (Real.log (x / ((aaDen i m : ℝ) * aaDen j m))) 0) ≤
      x * (adS p q + 3 * adS p q ^ 2) := by
  intro m
  obtain ⟨f,inj,mem,eq⟩ := adLeg hp hq pg le
  refine (adEmbed x (adBox p q) f inj mem eq).trans ?_
  have low := adTailLower pg le
  have pos (c : ℕ) (hc : c ∈ adTail p q) := hp.pos.trans_le (low c hc)
  have hole : (2,0) ∉ adTail p q ×ˢ range (2*(p*q)) := by
    intro e
    have : p ≤ 2 := low 2 (mem_product.mp e).1
    omega
  have lim (c : ℕ) (hc : c ∈ adTail p q) (d : ℕ) (hd : d ∈ adTail p q) :
      x ≤ 8 * ((c:ℝ)*d) := by
    apply hi.trans
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul (low c hc) (low d hd)) (by norm_num)
  refine (adSeparate x _ _ hole).trans ((add_le_add
    (adAnchor hx _ _ pos) (adBulk hx _ _ pos lim)).trans ?_)
  let S := ∑ c ∈ adTail p q, (c:ℝ)⁻¹
  have s0 : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have s1 : S ≤ adS p q := adTailUpper p q
  calc
    _ = x * (S + 3 * S^2) := by unfold S; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add s1
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 s1 2) (by norm_num))) hx.le

theorem adLarge (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (big : 11 ≤ q) :
    let m := 2*(p*q)-1
    let t := adNext p q
    ∀ a : ℕ, 2 ≤ a → Study03.total (m:=m) (fun i j =>
      max (Real.log (((t:ℝ)^2 / a) / ((aaDen i m : ℝ) * aaDen j m))) 0) <
      (((m:ℝ)-1) * (8 * Real.log ((t:ℝ)/(2*p)))) / a := by
  intro m t a ha
  obtain ⟨low,up⟩ := adBounds pg le
  have tp : 0 < t := by unfold t; omega
  have ap : 0 < (a:ℝ) := by positivity
  have hi : (t:ℝ)^2 / a ≤ 8 * (p:ℝ)^2 := by
    rw [div_le_iff₀ ap]
    have aug : (t:ℝ) ≤ 4*p := by exact_mod_cast up
    calc
      _ ≤ (4*(p:ℝ))^2 := pow_le_pow_left₀ (by positivity) aug 2
      _ = 8 * (p:ℝ)^2 * 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by positivity)
  refine lt_of_le_of_lt (adShuffle hp hq pg le (by positivity) hi) ?_
  rw [div_mul_eq_mul_div]
  apply (div_lt_div_iff_of_pos_right ap).mpr
  have one : 1 ≤ 2*(p*q) := by have := Nat.mul_le_mul pg (pg.trans le); omega
  have meq : (m:ℝ)-1 = 2*(p:ℝ)*q-2 := by
    unfold m
    rw [Nat.cast_sub one]
    push_cast
    ring
  rw [meq,← mul_assoc]
  exact adMargin hp hq pg le big

#print axioms adTailUpper
#print axioms adTailLower
#print axioms adShuffle
#print axioms adLarge
end Pairing.Work.Growth
