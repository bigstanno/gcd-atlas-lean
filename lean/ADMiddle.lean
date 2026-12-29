import ADLarge
import ADRight
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1700000
variable {p q t : ℕ}

/-- The chord between the endpoints lies below the logarithm and above the square. -/
theorem adSegment {u v w C R b : ℝ} (pu : 0 < u) (uv : u ≤ v) (vw : v ≤ w)
    (pc : 0 ≤ C) (pr : 0 < R) (pb : 0 < b)
    (left : u^2*C < R*Real.log (u/b))
    (right : w^2*C < R*Real.log (w/b)) :
    v^2*C < R*Real.log (v/b) := by
  rcases uv.eq_or_lt with h|l
  · exact h ▸ left
  rcases vw.eq_or_lt with h|r
  · rw [h]; exact right
  have pv := pu.trans l
  have pw := pv.trans r
  have pwv := sub_pos.mpr r
  have pvu := sub_pos.mpr l
  have pwu := sub_pos.mpr (l.trans r)
  have tangent (z : ℝ) (pz : 0 < z) :
      v * (Real.log (z/b) - Real.log (v/b)) ≤ z-v := by
    have h := Real.log_le_sub_one_of_pos (div_pos pz pv)
    rw [Real.log_div pz.ne' pv.ne'] at h
    rw [Real.log_div pz.ne' pb.ne', Real.log_div pv.ne' pb.ne']
    have eq : v * (z/v - 1) = z-v := by field_simp
    linarith only [mul_le_mul_of_nonneg_left h pv.le,eq]
  have logle :
      (w-v)*Real.log (u/b)+(v-u)*Real.log (w/b) ≤ (w-u)*Real.log (v/b) := by
    apply le_of_mul_le_mul_left _ pv
    linarith only [mul_le_mul_of_nonneg_left (tangent u pu) pwv.le,
      mul_le_mul_of_nonneg_left (tangent w pw) pvu.le]
  apply lt_of_mul_lt_mul_left _ pwu.le
  calc
    _ ≤ (w-v)*(u^2*C)+(v-u)*(w^2*C) := by
      linarith only [mul_nonneg (mul_nonneg (mul_nonneg pwu.le pwv.le) pvu.le) pc]
    _ < (w-v)*(R*Real.log (u/b))+(v-u)*(R*Real.log (w/b)) :=
      add_lt_add (mul_lt_mul_of_pos_left left pwv) (mul_lt_mul_of_pos_left right pvu)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left logle pr.le]

theorem adBandLow (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 11 ≤ q) :
    let u := min (adNext p q) (3*p)
    (u:ℝ)^2 * (adS p q + 3 * adS p q ^ 2) <
      (2*(p:ℝ)*q-2) * 8 * Real.log ((u:ℝ)/(2*p)) := by
  dsimp only
  by_cases h : p = 3
  · subst p
    rw [show min (adNext 3 q) (3*3) = 9 by unfold adNext; split_ifs <;> omega]
    push_cast
    have b : (11:ℝ) ≤ q := by exact_mod_cast big
    have qp : 0 < (q:ℝ) := by linarith
    have hs : adS 3 q ≤ 15/22 := by
      unfold adS
      push_cast
      field_simp
      linarith
    have hn : 0 ≤ adS 3 q := by unfold adS; positivity
    have hl : 1/3 ≤ Real.log (9/(2*3)) := by
      exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num))
    calc
      _ ≤ (9:ℝ)^2 * (15/22 + 3 * (15/22)^2) := by gcongr
      _ < (2*3*(q:ℝ)-2) * 8 * (1/3) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by linarith)
  · have u : adNext p q ≤ 3*p := by unfold adNext; split_ifs <;> omega
    rw [min_eq_left u]
    exact adMargin hp hq pg le big

theorem adBandLarge (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (big : 11 ≤ q)
    (lo : min (adNext p q) (3*p) ≤ t) (up : t ≤ 4*p) :
    let m := 2*(p*q)-1
    ∀ a : ℕ, 2 ≤ a → Study03.total (m:=m) (fun i j =>
      max (Real.log (((t:ℝ)^2 / a) / ((aaDen i m : ℝ) * aaDen j m))) 0) <
      (((m:ℝ)-1) * (8 * Real.log ((t:ℝ)/(2*p)))) / a := by
  intro m a ha
  have low := (adBounds pg le).1
  have tp : 0 < t := by omega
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
  refine adSegment ?_ (Nat.cast_le.mpr lo) (Nat.cast_le.mpr up) ?_ ?_ (by positivity)
    (adBandLow hp hq pg le big) (adRight hp hq pg le big)
  · exact Nat.cast_pos.mpr (by omega)
  · unfold adS; positivity
  · have pq : (3:ℝ) ≤ p := by exact_mod_cast pg
    have qq : (11:ℝ) ≤ q := by exact_mod_cast big
    nlinarith
#print axioms adBandLow
#print axioms adSegment
#print axioms adBandLarge
end Pairing.Work.Growth
