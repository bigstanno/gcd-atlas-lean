import ZPositive

noncomputable section
namespace Pairing.Work.Growth
open Set
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

def aaH (l : List ℕ) (x : ℝ) :=
  (l.map fun d : ℕ => (max (x - Real.log (d:ℝ)) 0)^2).sum

def aaDiff (u v : List ℕ) (x : ℝ) := 136 * aaH u x - aaH v x

private def aaDefect (a b p q : ℝ) : ℝ :=
  a*(max p 0)^2 + b*(max q 0)^2 - (max (a*p+b*q) 0)^2

private theorem aaSquareMix {a b : ℝ} (ab : a+b=1) (p q : ℝ) :
    a*p^2 + b*q^2 - (a*p+b*q)^2 = a*b*(p-q)^2 := by
  calc
    _ = (a+b)*(a*p^2 + b*q^2) - (a*p+b*q)^2 := by rw [ab,one_mul]
    _ = _ := by ring

private theorem aaDefectLower {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ab : a+b=1) (p q : ℝ) : 0 ≤ aaDefect a b p q := by
  have big : max (a*p+b*q) 0 ≤ a*max p 0 + b*max q 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) pa)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) pb))
      (add_nonneg (mul_nonneg pa (le_max_right _ _)) (mul_nonneg pb (le_max_right _ _)))
  unfold aaDefect
  apply sub_nonneg.mpr
  apply (pow_le_pow_left₀ (le_max_right _ _) big 2).trans
  exact sub_nonneg.mp ((aaSquareMix ab (max p 0) (max q 0)).symm ▸
    (mul_nonneg (mul_nonneg pa pb) (sq_nonneg (max p 0 - max q 0))))

/-- Each positive-part square is convex. The difference from a full square
is the negative of the reflected positive-part square, so its Jensen gap
is bounded above by the gap of the full square. -/
private theorem aaDefectUpper {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ab : a+b=1) (p q : ℝ) : aaDefect a b p q ≤ a*b*(p-q)^2 := by
  have split (u : ℝ) : (max u 0)^2 + (max (-u) 0)^2 = u^2 := by
    rcases le_total 0 u with h|h
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  have both : aaDefect a b p q + aaDefect a b (-p) (-q) = a*b*(p-q)^2 := by
    unfold aaDefect
    rw [show a*(-p)+b*(-q) = -(a*p+b*q) by ring,← aaSquareMix ab]
    linear_combination a * split p + b * split q - split (a*p+b*q)
  exact (le_add_of_nonneg_right (aaDefectLower pa pb ab (-p) (-q))).trans_eq both

private theorem aaDefectFull {a b p q : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ab : a+b=1) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    aaDefect a b p q = a*b*(p-q)^2 := by
  unfold aaDefect
  rw [max_eq_left pp,max_eq_left pq,
    max_eq_left (add_nonneg (mul_nonneg pa pp) (mul_nonneg pb pq))]
  exact aaSquareMix ab _ _

private def aaSlack (l : List ℕ) (a b x y : ℝ) : ℝ :=
  a*aaH l x + b*aaH l y - aaH l (a*x+b*y)

private theorem aaHCons (d : ℕ) (l : List ℕ) (x : ℝ) :
    aaH (d::l) x = (max (x - Real.log (d:ℝ)) 0)^2 + aaH l x := by simp [aaH]

private theorem aaSlackCons {a b : ℝ} (ab : a+b=1) (d : ℕ) (l : List ℕ) (x y : ℝ) :
    aaSlack (d::l) a b x y =
      aaDefect a b (x-Real.log d) (y-Real.log d) + aaSlack l a b x y := by
  have move (w : ℝ) : a*(x-w)+b*(y-w)=a*x+b*y-w := by
    linear_combination -w*ab
  unfold aaSlack aaDefect
  simp only [aaHCons,move]
  ring

private theorem aaAtLeast {a b x y : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ab : a+b=1) (lx : Real.log 36 ≤ x) (ly : Real.log 36 ≤ y) (l : List ℕ) :
    (l.count 36 : ℝ)*(a*b*(x-y)^2) ≤ aaSlack l a b x y := by
  induction l with
  | nil => simp [aaSlack,aaH]
  | cons d l ih =>
    rw [aaSlackCons ab]
    by_cases e : d = 36
    · subst d
      rw [List.count_cons_self,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
        aaDefectFull pa pb ab (sub_nonneg.mpr lx) (sub_nonneg.mpr ly),sub_sub_sub_cancel_right]
      linarith only [ih]
    · rw [List.count_cons_of_ne e]
      exact ih.trans (le_add_of_nonneg_left (aaDefectLower pa pb ab _ _))

private theorem aaAtMost {a b x y : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ab : a+b=1) (hx : x ≤ Real.log 128) (hy : y ≤ Real.log 128)
    (l : List ℕ) (pos : ∀ d ∈ l, 0 < d) :
    aaSlack l a b x y ≤
      ((l.filter (fun d => decide (d < 128))).length : ℝ)*(a*b*(x-y)^2) := by
  induction l with
  | nil => simp [aaSlack,aaH]
  | cons d l ih =>
    have rest := ih (fun e h => pos e (List.mem_cons_of_mem _ h))
    rw [aaSlackCons ab]
    by_cases e : d < 128
    · have defle := aaDefectUpper pa pb ab (x-Real.log d) (y-Real.log d)
      rw [sub_sub_sub_cancel_right] at defle
      simp only [List.filter_cons,decide_eq_true e,ite_true,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [rest,defle]
    · have dl : Real.log 128 ≤ Real.log d := Real.strictMonoOn_log.monotoneOn
        (show (128:ℝ) ∈ Ioi 0 by norm_num)
        (show (d:ℝ) ∈ Ioi 0 by rw [mem_Ioi]; exact_mod_cast pos d (by simp))
        (by exact_mod_cast le_of_not_gt e)
      have X := sub_nonpos.mpr (hx.trans dl)
      have Y := sub_nonpos.mpr (hy.trans dl)
      have M := add_nonpos (mul_nonpos_of_nonneg_of_nonpos pa X)
        (mul_nonpos_of_nonneg_of_nonpos pb Y)
      simpa [List.filter_cons,e,aaDefect,max_eq_right X,max_eq_right Y,max_eq_right M] using rest

/-- The four or more terms at 36 provide at least 544 full squares
after scaling. Each lower-table term below 128 uses at most one. -/
theorem aaConvexEarly (u v : List ℕ) (pv : ∀ d ∈ v, 0 < d) (peak : 4 ≤ u.count 36)
    (few : (v.filter (fun d => decide (d < 128))).length ≤ 544) :
    ConvexOn ℝ (Icc (Real.log 36) (Real.log 128)) (aaDiff u v) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b pa pb ab
  have lo := aaAtLeast pa pb ab hx.1 hy.1 u
  have hi := aaAtMost pa pb ab hx.2 hy.2 v pv
  have counts : ((v.filter (fun d => decide (d < 128))).length : ℝ)
      ≤ 136 * (u.count 36 : ℝ) := by
    exact_mod_cast (show (v.filter (fun d => decide (d < 128))).length ≤ 136*u.count 36 by omega)
  have bound := mul_le_mul_of_nonneg_right counts (mul_nonneg (mul_nonneg pa pb) (sq_nonneg (x-y)))
  simp only [smul_eq_mul,aaDiff]
  unfold aaSlack at lo hi
  linarith only [lo,hi,bound]

private theorem aaContinuous (l : List ℕ) : Continuous (aaH l) := by
  induction l with
  | nil =>
    rw [show aaH [] = fun _ => 0 by funext x; simp [aaH]]
    exact continuous_const
  | cons d l ih =>
    have h : aaH (d::l) = fun x => (max (x-Real.log d) 0)^2 + aaH l x :=
      funext (aaHCons d l)
    rw [h]
    have first : Continuous (fun x : ℝ => (max (x-Real.log d) 0)^2) :=
      ((continuous_id.sub continuous_const).max continuous_const).pow 2
    exact first.add ih

private theorem aaBefore (u v : List ℕ) (pu : ∀ d ∈ u, 36 ≤ d)
    (x : ℝ) (hx : x ≤ Real.log 36) : aaDiff u v x ≤ 0 := by
  have zero : aaH u x = 0 := by
    induction u with
    | nil => simp [aaH]
    | cons d u ih =>
      have le : Real.log 36 ≤ Real.log d := Real.log_le_log (by norm_num)
        (by exact_mod_cast pu d (by simp))
      rw [aaHCons,max_eq_right (sub_nonpos.mpr (hx.trans le)),
        ih (fun e he => pu e (List.mem_cons_of_mem _ he))]
      norm_num
  have nn : 0 ≤ aaH v x := by
    induction v with
    | nil => simp [aaH]
    | cons d v ih => rw [aaHCons]; exact add_nonneg (sq_nonneg _) ih
  unfold aaDiff
  rw [zero,mul_zero,zero_sub]
  exact neg_nonpos.mpr nn

/-- A nonpositive initial segment followed by a nonnegative final segment.
This allows a flat interval of zeroes at the cut. -/
theorem aaEarly (u v : List ℕ) (pu : ∀ d ∈ u, 36 ≤ d) (pv : ∀ d ∈ v, 0 < d)
    (peak : 4 ≤ u.count 36) (few : (v.filter (fun d => decide (d < 128))).length ≤ 544)
    (tail : ∀ x : ℝ, Real.log 128 ≤ x → 0 < aaDiff u v x) :
    ∃ c : ℝ, (∀ x, x ≤ c → aaDiff u v x ≤ 0) ∧ (∀ x, c ≤ x → 0 ≤ aaDiff u v x) := by
  have cv := aaConvexEarly u v pv peak few
  have cont : Continuous (aaDiff u v) :=
    (continuous_const.mul (aaContinuous u)).sub (aaContinuous v)
  let s := {x ∈ Icc (Real.log 36) (Real.log 128) | aaDiff u v x ≤ 0}
  have cp : IsCompact s := isCompact_Icc.inter_right (isClosed_le cont continuous_const)
  have start : Real.log 36 ∈ s :=
    ⟨⟨le_rfl, Real.log_le_log (by norm_num) (by norm_num)⟩, aaBefore u v pu _ le_rfl⟩
  obtain ⟨c,hc,top⟩ := cp.exists_isGreatest ⟨_,start⟩
  refine ⟨c,?_,?_⟩
  · intro x xc
    rcases le_total x (Real.log 36) with small|big
    · exact aaBefore u v pu _ small
    · have sub : Icc (Real.log 36) c ⊆ s := (cv.convex_le 0).ordConnected.out start hc
      exact (sub ⟨big,xc⟩).2
  · intro x cx
    by_contra! neg
    have hi : x < Real.log 128 := lt_of_not_ge fun h => (tail x h).not_ge neg.le
    obtain ⟨y,hy,eq⟩ := intermediate_value_Ioo hi.le cont.continuousOn ⟨neg,tail _ le_rfl⟩
    have mem : y ∈ s := ⟨⟨(hc.1.1.trans cx).trans hy.1.le,hy.2.le⟩,eq.le⟩
    exact (cx.trans_lt hy.1).not_ge (top mem)

#print axioms aaConvexEarly
#print axioms aaEarly
end Pairing.Work.Growth
