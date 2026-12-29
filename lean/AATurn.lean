import AAForward
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


variable {f g : ℝ → ℝ}

/-- A continuous profile that starts nonpositive and is positive somewhere
either has the desired weak sign cut or has a positive point followed
by a strictly negative point. Zeros and flat stretches are allowed. -/
theorem aaSeparate (cont : Continuous f)
    (init : ∃ l : ℝ, ∀ x, x ≤ l → f x ≤ 0) (pos : ∃ x, 0 < f x)
    (nr : ¬∃ x y, x < y ∧ 0 < f x ∧ f y < 0) :
    ∃ c : ℝ, (∀ x, x ≤ c → f x ≤ 0) ∧ (∀ x, c ≤ x → 0 ≤ f x) := by
  obtain ⟨l,hl⟩ := init
  let s := {x | 0 < f x}
  have nonempty : s.Nonempty := pos
  have bounded : BddBelow s := ⟨l,fun x hx => le_of_not_gt fun lt =>
    (show 0 < f x from hx).not_ge (hl x lt.le)⟩
  let c := sInf s
  have left : Set.Iio c ⊆ {x | f x ≤ 0} := by
    intro x hx
    change f x ≤ 0
    exact le_of_not_gt fun h => (show x < c from hx).not_ge (csInf_le bounded h)
  have right : Set.Ioi c ⊆ {x | 0 ≤ f x} := by
    intro y hy
    obtain ⟨x,hx,lt⟩ := exists_lt_of_csInf_lt nonempty (show sInf s < y from hy)
    change 0 ≤ f y
    exact le_of_not_gt fun neg => nr ⟨x,y,lt,hx,neg⟩
  have a := closure_minimal left (isClosed_le cont continuous_const)
  have b := closure_minimal right (isClosed_le continuous_const cont)
  rw [closure_Iio] at a
  rw [closure_Ioi] at b
  exact ⟨c,fun _ h => a h,fun _ h => b h⟩

private theorem aaRise (h : ∀ t, HasDerivAt f (2*g t) t) {a b : ℝ}
    (lt : a < b) (up : f a < f b) : ∃ x ∈ Set.Ioo a b, 0 < g x := by
  have c : Continuous f := continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f (fun t => 2*g t) lt c.continuousOn
    (fun t _ => h t)
  have pos := div_pos (sub_pos.mpr up) (sub_pos.mpr lt)
  rw [← e] at pos
  exact ⟨x,hx,by linarith only [pos]⟩

theorem aaTurns (h : ∀ t, HasDerivAt f (2*g t) t)
    (ini : ∃ l : ℝ, ∀ x, x ≤ l → f x ≤ 0)
    (last : ∃ r : ℝ, ∀ x, r ≤ x → 0 ≤ f x)
    (x y : ℝ) (xy : x < y) (pos : 0 < f x) (neg : f y < 0) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ 0 < g a ∧ g b < 0 ∧ 0 < g c := by
  obtain ⟨l,hl⟩ := ini
  obtain ⟨r,hr⟩ := last
  have lx : l < x := lt_of_not_ge fun e => pos.not_ge (hl x e)
  have yr : y < r := lt_of_not_ge fun e => neg.not_ge (hr y e)
  obtain ⟨a,ha,p⟩ := aaRise h lx ((hl _ le_rfl).trans_lt pos)
  obtain ⟨c,hc,q⟩ := aaRise h yr (neg.trans_le (hr _ le_rfl))
  have inv (t : ℝ) : HasDerivAt (fun z => -f z) (2*(-g t)) t := by
    rw [mul_neg]
    exact (h t).neg
  obtain ⟨b,hb,w⟩ := aaRise (g:=fun t => -g t) inv xy (neg_lt_neg (neg.trans pos))
  exact ⟨a,b,c,ha.2.trans hb.1,hb.2.trans hc.1,p,neg_pos.mp w,q⟩

theorem aaInitial (n : ℕ) (hn : 4 ≤ n) :
    ∃ l : ℝ, ∀ x : ℝ, x ≤ l → zGap n (-x) ≤ 0 := by
  let r := Study03.unit3 (Study03.ell n)
  refine ⟨-Real.log r,fun x h => ?_⟩
  have lo : Real.log r ≤ -x := by linarith only [h]
  have zero : zCut (1 : Perm (Fin (n-1))) (-x) = 0 := by
    unfold zCut
    refine sum_eq_zero (fun i _ => sum_eq_zero (fun j _ => ?_))
    split
    · rfl
    · rename_i ne
      have a := (Real.log_le_log (zAtomPos 1 i j) (zCap hn i j ne)).trans lo
      rw [max_eq_right (sub_nonpos.mpr a)]
      norm_num
  unfold zGap
  rw [zero]
  apply sub_nonpos.mpr
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine sum_nonneg fun σ _ => sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem aaGainLoss {n : ℕ} (hn : 4 ≤ n) (above : 1 < nScore 1 n)
    (failure : ¬ ZOneCut n) :
    ∃ x y : ℝ, x < y ∧ 0 < zGap n (-x) ∧ zGap n (-y) < 0 := by
  have c : Continuous (fun t => zGap n (-t)) := continuous_iff_continuousAt.mpr
    fun t => (aaGapSlope n t).continuousAt
  by_contra no
  obtain ⟨t,l,r⟩ := aaSeparate c (aaInitial n hn) (aaSomeSquare hn above) no
  apply failure
  refine ⟨-t,fun x h => ?_,fun x h => ?_⟩
  · simpa only [neg_neg] using r (-x) (by linarith only [h])
  · simpa only [neg_neg] using l (-x) (by linarith only [h])

#print axioms aaSeparate
#print axioms aaTurns
#print axioms aaInitial
#print axioms aaGainLoss
end Pairing.Work.Growth
