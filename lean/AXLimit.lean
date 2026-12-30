import AEScore

/- Fixed n throughout. There is no uniform gap assumption. -/

noncomputable section
namespace Pairing.Work.Growth.Dichotomy
open Filter Topology Finset Board
open scoped Classical
set_option maxHeartbeats 1800000

private theorem powerLimit {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    Tendsto (fun a : ℝ => x^a/y^a) atTop (𝓝 (if x = y then (1:ℝ) else 0)) := by
  rcases h.eq_or_lt with rfl|lt
  · simpa only [ite_true, div_self (Real.rpow_pos_of_pos hx _).ne'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  rw [ite_eq_right lt.ne]
  have hy := hx.trans lt
  have big := tendsto_rpow_atTop_of_base_gt_one (y/x) ((one_lt_div hx).mpr lt)
  simpa only [Pi.inv_def,Real.div_rpow hy.le hx.le, inv_div] using big.inv_tendsto_atTop

private theorem cancelScales (A W V M w v : ℝ) (hw : w ≠ 0) (hv : v ≠ 0) :
    (A/(w*v))/(V/v)/((W/w)/M) = (A/V)/(W/M) := by
  have swap (x y z : ℝ) : x/y/z = x/z/y := by rw [div_div, div_div, mul_comm]
  rw [← div_div, div_div_div_cancel_right₀ hv, swap W w M, swap A w V,
    div_div_div_cancel_right₀ hw]

private theorem scaledId {n : ℕ} (hn : 4 ≤ n) (b : ℝ) (hb : 0 < b) (a : ℝ) :
    let m := n-1
    let W := fun k : Fin m × Fin m => aeW a k / (1/2:ℝ)^a
    let V := fun k : Fin m × Fin m => aeV a k / b^a
    ((∑ k ∈ acPairs m, W k * V k) / (∑ k ∈ acPairs m, V k)) /
      ((∑ k ∈ acPairs m, W k) / ((m:ℝ)*(m-1))) = nScore a n := by
  dsimp only
  simp only [div_mul_div_comm,←Finset.sum_div]
  rw [cancelScales _ _ _ _ _ _ (Real.rpow_pos_of_pos (by norm_num) a).ne'
    (Real.rpow_pos_of_pos hb a).ne',pIdentity a hn]
  simp only [aeW,aeV,← aeSum]

private theorem countRatio {n : ℕ} (hn : 4 ≤ n) :
    let m := n-1
    1 / (((2*(m/2):ℕ):ℝ) / ((m:ℝ)*(m-1))) =
      if 2 ∣ n then (n:ℝ)-1 else (n:ℝ)-2 := by
  dsimp only
  have h1 : (1:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 1 < n-1 by omega)
  have h0 : 0 < ((n-1:ℕ):ℝ) := by linarith
  have h2 : 0 < ((n-1:ℕ):ℝ)-1 := by linarith
  rw [one_div,inv_div]
  split
  · have e : ((2*((n-1)/2):ℕ):ℝ) = ((n-1:ℕ):ℝ)-1 := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast (show 2*((n-1)/2)+1 = n-1 by omega)
    rw [e,mul_div_cancel_right₀ _ h2.ne', Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  · rw [show 2*((n-1)/2) = n-1 by omega,mul_div_cancel_left₀ _ h0.ne',
      Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    ring

/-- The maximal incoming products may have arbitrary positive multiplicity.
    Only their simultaneous attainment of a maximal old edge matters. -/
theorem jointLimit {n : ℕ} (hn : 4 ≤ n) (P : Prop) (b : ℝ) (hb : 0 < b)
    (hw : ∀ k ∈ acPairs (n-1), aeW 1 k ≤ 1/2)
    (hc : ((acPairs (n-1)).filter (fun k => aeW 1 k = 1/2)).card = 2*((n-1)/2))
    (hv : ∀ k ∈ acPairs (n-1), aeV 1 k ≤ b)
    (he : ∃ k ∈ acPairs (n-1), aeV 1 k = b)
    (hm : ∀ k ∈ acPairs (n-1), aeV 1 k = b → (aeW 1 k = 1/2 ↔ P)) :
    Tendsto (fun a : ℝ => nScore a n) atTop
      (𝓝 (if P then (if 2 ∣ n then (n:ℝ)-1 else (n:ℝ)-2) else 0)) := by
  let m := n-1
  let M : ℝ := (m:ℝ)*(m-1)
  let s := acPairs m
  let W := fun (k : Fin m × Fin m) (a : ℝ) => aeW a k / (1/2:ℝ)^a
  let V := fun (k : Fin m × Fin m) (a : ℝ) => aeV a k / b^a
  let w := fun k : Fin m × Fin m => if aeW 1 k = 1/2 then (1:ℝ) else 0
  let v := fun k : Fin m × Fin m => if aeV 1 k = b then (1:ℝ) else 0
  have lw (k) (hk : k ∈ s) : Tendsto (W k) atTop (𝓝 (w k)) := by
    have e : W k = fun a : ℝ => (aeW 1 k)^a / (1/2:ℝ)^a := by
      funext a; exact congrArg (· / (1/2:ℝ)^a) (Halves.power a _ _)
    rw [e]
    exact powerLimit (Study03.kn _ _) (hw k hk)
  have lv (k) (hk : k ∈ s) : Tendsto (V k) atTop (𝓝 (v k)) := by
    have e : V k = fun a : ℝ => (aeV 1 k)^a / b^a := by
      funext a
      unfold V aeV
      rw [Real.mul_rpow (Study03.kn _ _).le (Study03.kn _ _).le,
        Halves.power a, Halves.power a]
    rw [e]
    exact powerLimit (mul_pos (Study03.kn _ _) (Study03.kn _ _)) (hv k hk)
  have lj (k) (hk : k ∈ s) :
      Tendsto (fun a => W k a * V k a) atTop (𝓝 ((if P then (1:ℝ) else 0) * v k)) := by
    have e : w k * v k = (if P then (1:ℝ) else 0) * v k := by
      by_cases h : aeV 1 k = b
      · simp only [w, hm k hk h]
      · simp [v,h]
    rw [← e]
    exact (lw k hk).mul (lv k hk)
  have vs : 0 < ∑ k ∈ s, v k := by
    unfold v
    rw [sum_boole,Nat.cast_pos,card_pos]
    obtain ⟨k,hk,ek⟩ := he
    exact ⟨k,mem_filter.mpr ⟨hk,ek⟩⟩
  have ws : (∑ k ∈ s, w k) = ((2*((n-1)/2):ℕ):ℝ) := by
    unfold w s m
    rw [sum_boole,hc]
  have wp : 0 < (∑ k ∈ s, w k)/M := by
    rw [ws]
    exact div_pos (Nat.cast_pos.mpr (by omega)) (aePop (by unfold m; omega))
  have h := ((tendsto_finsetSum s lj).div (tendsto_finsetSum s lv) vs.ne').div
    ((tendsto_finsetSum s lw).div_const M) wp.ne'
  rw [← mul_sum,mul_div_cancel_right₀ _ vs.ne', ws] at h
  have e : (if P then (1:ℝ) else 0) / (((2*((n-1)/2):ℕ):ℝ) / M) =
      if P then (if 2 ∣ n then (n:ℝ)-1 else (n:ℝ)-2) else 0 := by
    by_cases hp : P
    · simpa only [hp, ite_true] using countRatio hn
    · simp [hp]
  rw [e] at h
  exact h.congr' (Eventually.of_forall (fun a => scaledId hn b hb a))

#print axioms jointLimit
end Pairing.Work.Growth.Dichotomy

