import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set
noncomputable section
namespace Atlas
def strip := Ioo (1/2 : ℝ) 1
def lo : ℝ := 27737560827/34359738368
def hi : ℝ := 27737560833/34359738368

-- Compare secants whose intervals are disjoint or meet at an endpoint.
lemma ordered {f : ℝ → ℝ} (hf : ConvexOn ℝ strip f)
    {a b c d : ℝ} (ha : a ∈ strip) (hd : d ∈ strip)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (f b-f a)/(b-a) ≤ (f d-f c)/(d-c) := by
  rcases hbc.eq_or_lt with h|h
  · subst c
    exact hf.slope_mono_adjacent ha hd hab hcd
  · unfold strip at *
    have hb : b ∈ Ioo (1/2 : ℝ) 1 := ⟨ha.1.trans hab, h.trans (hcd.trans hd.2)⟩
    have hc : c ∈ Ioo (1/2 : ℝ) 1 := ⟨hb.1.trans h, hcd.trans hd.2⟩
    exact (hf.slope_mono_adjacent ha hc hab h).trans (hf.slope_mono_adjacent hb hd h hcd)

def gap (C Y : ℝ → ℝ) (x : ℝ) := Real.log (C x) - Real.log (Y x)

structure Shape (C Y : ℝ → ℝ) : Prop where
  pc : ∀ x ∈ strip, 0 < C x
  py : ∀ x ∈ strip, 0 < Y x
  cc : ConvexOn ℝ strip (fun x => Real.log (C x))
  cy : ConvexOn ℝ strip (fun x => Real.log (Y x))
  cont : ContinuousOn (gap C Y) (Icc lo hi)
  left : ∀ x ∈ strip, x < 21/32 → Y x < C x
  right : ∀ x ∈ strip, 29/32 < x → C x < Y x

lemma cell {C Y : ℝ → ℝ} (h : Shape C Y) {a b c d : ℝ}
    (ha : a ∈ strip) (hd : d ∈ strip) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (width : d-c=b-a) (bound : C d * Y a < Y b * C c) :
    StrictAntiOn (gap C Y) (Icc b c) := by
  have hb : b ∈ strip := ⟨ha.1.trans hab,hbc.trans (hcd.trans hd.2)⟩
  have hc : c ∈ strip := ⟨hb.1.trans hbc,hcd.trans hd.2⟩
  have step := Real.log_lt_log (mul_pos (h.pc d hd) (h.py a ha)) bound
  rw [Real.log_mul (h.pc d hd).ne' (h.py a ha).ne',
      Real.log_mul (h.py b hb).ne' (h.pc c hc).ne'] at step
  intro x hx y hy hxy
  have xs : x ∈ strip := ⟨hb.1.trans_le hx.1,hx.2.trans_lt hc.2⟩
  have ys : y ∈ strip := ⟨hb.1.trans_le hy.1,hy.2.trans_lt hc.2⟩
  have u := ordered h.cc xs hd hxy hy.2 hcd
  have v := ordered h.cy ha ys hab hx.1 hxy
  rw [width] at u
  have w : (Real.log (C d)-Real.log (C c))/(b-a) <
      (Real.log (Y b)-Real.log (Y a))/(b-a) :=
    (div_lt_div_iff_of_pos_right (sub_pos.mpr hab)).2 (by linarith)
  have q := (div_lt_div_iff_of_pos_right (sub_pos.mpr hxy)).1 ((u.trans_lt w).trans_le v)
  unfold gap
  linarith

lemma glue {f : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (l : StrictAntiOn f (Icc a b)) (r : StrictAntiOn f (Icc b c)) :
    StrictAntiOn f (Icc a c) := by
  intro x hx y hy lt
  rcases le_total y b with hyb|hby
  · exact l ⟨hx.1,lt.le.trans hyb⟩ ⟨hy.1,hyb⟩ lt
  rcases le_total b x with hbx|hxb
  · exact r ⟨hbx,hx.2⟩ ⟨hby,hy.2⟩ lt
  rcases hxb.eq_or_lt with h|h
  · exact r ⟨h.ge,hx.2⟩ ⟨hby,hy.2⟩ lt
  rcases hby.eq_or_lt with k|k
  · exact l ⟨hx.1,hxb⟩ ⟨hy.1,k.ge⟩ lt
  exact (r ⟨le_rfl,bc⟩ ⟨hby,hy.2⟩ k).trans (l ⟨hx.1,hxb⟩ ⟨ab,le_rfl⟩ h)
lemma finish {C Y : ℝ → ℝ} (h : Shape C Y)
    (decr : StrictAntiOn (gap C Y) (Icc (21/32) (29/32)))
    (l : Y lo < C lo) (r : C hi < Y hi) :
    ∃ s ∈ Ioo lo hi, C s = Y s ∧ ∀ t ∈ strip, C t = Y t → t = s := by
  have ls : lo ∈ strip := by norm_num [strip,lo]
  have hs : hi ∈ strip := by norm_num [strip,hi]
  have gl : 0 < gap C Y lo := sub_pos.mpr (Real.log_lt_log (h.py lo ls) l)
  have gr : gap C Y hi < 0 := sub_neg.mpr (Real.log_lt_log (h.pc hi hs) r)
  obtain ⟨s,bs,gs⟩ := intermediate_value_Icc' (show lo ≤ hi by norm_num [lo,hi]) h.cont
    (show (0:ℝ) ∈ Icc (gap C Y hi) (gap C Y lo) from ⟨gr.le,gl.le⟩)
  have sl : lo < s := lt_of_le_of_ne bs.1 (by intro eq; rw [eq,gs] at gl; exact lt_irrefl _ gl)
  have sr : s < hi := lt_of_le_of_ne bs.2 (by intro eq; rw [← eq,gs] at gr; exact lt_irrefl _ gr)
  have ss : s ∈ strip := ⟨ls.1.trans sl,sr.trans hs.2⟩
  have sm : s ∈ Icc (21/32 : ℝ) (29/32) :=
    ⟨le_trans (by norm_num [lo] : (21/32:ℝ) ≤ lo) sl.le,
     le_trans sr.le (by norm_num [hi] : hi ≤ (29/32:ℝ))⟩
  refine ⟨s,⟨sl,sr⟩, Real.log_injOn_pos (h.pc s ss) (h.py s ss) (sub_eq_zero.mp gs), ?_⟩
  intro t ht eq
  have tm : t ∈ Icc (21/32 : ℝ) (29/32) :=
    ⟨le_of_not_gt (fun lt => (h.left t ht lt).ne eq.symm),
     le_of_not_gt (fun gt => (h.right t ht gt).ne eq)⟩
  exact decr.injOn tm sm (by rw [gs]; simp [gap,eq])


-- Explicit analytic targets. Only positive series arguments are used on strip.
def zetaPos (x : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ)+1) ^ (-x)
def mass (s : ℝ) : ℝ :=
  2 * (∑' n : ℕ, ((∑ i ∈ Finset.range n, ((i:ℝ)+1) ^ (-s)) *
      ((n:ℝ)+1) ^ (-s-1))) / zetaPos (2*s+1)
def numerator (s : ℝ) : ℝ :=
  let z := zetaPos (2*s)
  let u := (2:ℝ)^(-2*s)
  z^3 / zetaPos (4*s) * (1/u + (1-u)*(3-u)/(1+u)) + z*(3-u-1/u)
def denominator (s : ℝ) : ℝ := mass s * ((2:ℝ)^s + (2:ℝ)^(-s))/(1-s)

lemma products {a b c d u v w z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (au : a ≤ u) (bv : b ≤ v) (wc : w ≤ c) (zd : z ≤ d)
    (pw : 0 < w) (pz : 0 < z) (cmp : u*v < w*z) : a*b < c*d :=
  lt_of_le_of_lt (mul_le_mul au bv hb.le (ha.le.trans au))
    (lt_of_lt_of_le cmp (mul_le_mul wc zd pz.le (pw.le.trans wc)))
structure Enclosures (C Y : ℝ → ℝ) : Prop where
  e210 : C (23/32) ≤ 77092/1000
  e211 : Y (20/32) ≤ 54119/1000
  e212 : 47082/1000 ≤ Y (21/32)
  e213 : 104249/1000 ≤ C (22/32)
  e220 : C (24/32) ≤ 60220/1000
  e221 : Y (21/32) ≤ 47083/1000
  e222 : 43040/1000 ≤ Y (22/32)
  e223 : 77091/1000 ≤ C (23/32)
  e230 : C (25/32) ≤ 48999/1000
  e231 : Y (22/32) ≤ 43041/1000
  e232 : 40894/1000 ≤ Y (23/32)
  e233 : 60219/1000 ≤ C (24/32)
  e240 : C (26/32) ≤ 41139/1000
  e241 : Y (23/32) ≤ 40895/1000
  e242 : 40174/1000 ≤ Y (24/32)
  e243 : 48998/1000 ≤ C (25/32)
  e250 : C (27/32) ≤ 35403/1000
  e251 : Y (24/32) ≤ 40175/1000
  e252 : 40743/1000 ≤ Y (25/32)
  e253 : 41138/1000 ≤ C (26/32)
  e260 : C (28/32) ≤ 31079/1000
  e261 : Y (25/32) ≤ 40744/1000
  e262 : 42724/1000 ≤ Y (26/32)
  e263 : 35402/1000 ≤ C (27/32)
  e270 : C (29/32) ≤ 27729/1000
  e271 : Y (26/32) ≤ 42725/1000
  e272 : 46562/1000 ≤ Y (27/32)
  e273 : 31078/1000 ≤ C (28/32)
  e280 : C (30/32) ≤ 25077/1000
  e281 : Y (27/32) ≤ 46563/1000
  e282 : 53316/1000 ≤ Y (28/32)
  e283 : 27728/1000 ≤ C (29/32)
  loU : Y lo ≤ 422808762342/10000000000
  loL : 422808762537/10000000000 ≤ C lo
  hiU : C hi ≤ 422808762189/10000000000
  hiL : 422808762389/10000000000 ≤ Y hi

set_option maxHeartbeats 2000000 in
theorem byBounds {numerator denominator : ℝ → ℝ} (h : Shape numerator denominator)
    (e : Enclosures numerator denominator) :
    ∃ s ∈ Ioo lo hi, numerator s = denominator s ∧
      ∀ t ∈ strip, numerator t = denominator t → t = s := by
  have g21 : StrictAntiOn (gap numerator denominator) (Icc (21/32) (22/32)) := by
    refine cell h (a := 20/32) (d := 23/32) (by norm_num [strip]) (by norm_num [strip]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact products (h.pc _ (by norm_num [strip])) (h.py _ (by norm_num [strip]))
      e.e210 e.e211 e.e212 e.e213 (by norm_num) (by norm_num) (by norm_num)
  have g22 : StrictAntiOn (gap numerator denominator) (Icc (22/32) (23/32)) := by
    refine cell h (a := 21/32) (d := 24/32) (by norm_num [strip]) (by norm_num [strip]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact products (h.pc _ (by norm_num [strip])) (h.py _ (by norm_num [strip]))
      e.e220 e.e221 e.e222 e.e223 (by norm_num) (by norm_num) (by norm_num)
  have g23 : StrictAntiOn (gap numerator denominator) (Icc (23/32) (24/32)) := by
    refine cell h (a := 22/32) (d := 25/32) (by norm_num [strip]) (by norm_num [strip]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact products (h.pc _ (by norm_num [strip])) (h.py _ (by norm_num [strip]))
      e.e230 e.e231 e.e232 e.e233 (by norm_num) (by norm_num) (by norm_num)
  have g24 : StrictAntiOn (gap numerator denominator) (Icc (24/32) (25/32)) := by
    refine cell h (a := 23/32) (d := 26/32) (by norm_num [strip]) (by norm_num [strip]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact products (h.pc _ (by norm_num [strip])) (h.py _ (by norm_num [strip]))
      e.e240 e.e241 e.e242 e.e243 (by norm_num) (by norm_num) (by norm_num)
  have g25 : StrictAntiOn (gap numerator denominator) (Icc (25/32) (26/32)) := by
    refine cell h (a := 24/32) (d := 27/32) (by norm_num [strip]) (by norm_num [strip]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact products (h.pc _ (by norm_num [strip])) (h.py _ (by norm_num [strip]))
      e.e250 e.e251 e.e252 e.e253 (by norm_num) (by norm_num) (by norm_num)
  have g26 : StrictAntiOn (gap numerator denominator) (Icc (26/32) (27/32)) := by
    refine cell h (a := 25/32) (d := 28/32) (by norm_num [strip]) (by norm_num [strip]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact products (h.pc _ (by norm_num [strip])) (h.py _ (by norm_num [strip]))
      e.e260 e.e261 e.e262 e.e263 (by norm_num) (by norm_num) (by norm_num)
  have g27 : StrictAntiOn (gap numerator denominator) (Icc (27/32) (28/32)) := by
    refine cell h (a := 26/32) (d := 29/32) (by norm_num [strip]) (by norm_num [strip]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact products (h.pc _ (by norm_num [strip])) (h.py _ (by norm_num [strip]))
      e.e270 e.e271 e.e272 e.e273 (by norm_num) (by norm_num) (by norm_num)
  have g28 : StrictAntiOn (gap numerator denominator) (Icc (28/32) (29/32)) := by
    refine cell h (a := 27/32) (d := 30/32) (by norm_num [strip]) (by norm_num [strip]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    exact products (h.pc _ (by norm_num [strip])) (h.py _ (by norm_num [strip]))
      e.e280 e.e281 e.e282 e.e283 (by norm_num) (by norm_num) (by norm_num)
  have d22 := glue (by norm_num) (by norm_num) g21 g22
  have d23 := glue (by norm_num) (by norm_num) d22 g23
  have d24 := glue (by norm_num) (by norm_num) d23 g24
  have d25 := glue (by norm_num) (by norm_num) d24 g25
  have d26 := glue (by norm_num) (by norm_num) d25 g26
  have d27 := glue (by norm_num) (by norm_num) d26 g27
  have d28 := glue (by norm_num) (by norm_num) d27 g28
  exact finish h d28 (lt_of_le_of_lt e.loU (lt_of_lt_of_le (by norm_num) e.loL))
    (lt_of_le_of_lt e.hiU (lt_of_lt_of_le (by norm_num) e.hiL))

theorem limit_unique (h : Shape numerator denominator)
    (e : Enclosures numerator denominator) :
    ∃ s ∈ Ioo lo hi, numerator s = denominator s ∧
      ∀ t ∈ strip, numerator t = denominator t → t = s := byBounds h e

#print axioms limit_unique
end Atlas
