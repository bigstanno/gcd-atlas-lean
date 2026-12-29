import ZConvex
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

attribute [local irreducible] zObs zNull nScore
variable {r a b u B : ℝ} {n : ℕ}

theorem zRising {g : ℝ → ℝ} (cv : ConvexOn ℝ Set.univ g)
    (ua : u < a) (ab : a < b) (lt : g u < g a) : g a < g b := by
  let s := (b-a)/(b-u)
  let t := (a-u)/(b-u)
  have ub := ua.trans ab
  have den := sub_pos.mpr ub
  have ps : 0 < s := div_pos (sub_pos.mpr ab) den
  have pt : 0 < t := div_pos (sub_pos.mpr ua) den
  have total : s+t = 1 := by unfold s t; field_simp; ring
  have mix : s*u + t*b = a := by unfold s t; field_simp; ring
  have h := cv.2 (Set.mem_univ u) (Set.mem_univ b) ps.le pt.le total
  simp only [smul_eq_mul,mix] at h
  by_contra! no
  linarith only [h,mul_lt_mul_of_pos_left lt ps,mul_le_mul_of_nonneg_left no pt.le,
    congrArg (· * g a) total]

/-- Once the rescaled mean catches the observed sum above the anchor,
the score is strictly smaller at every later exponent. -/
theorem zAfter (hn : 4 ≤ n) (hr : 0 < r) (dec : Antitone (zObs n r))
    (init : zNull n r u < B) (floorB : ∀ x, u ≤ x → B ≤ zObs n r x)
    (ua : u ≤ a) (ab : a < b) (atA : nScore a n ≤ 1) : nScore b n < nScore a n := by
  have pos := zPos hn hr a
  rw [zScale n hr] at atA
  have rise := init.trans_le ((floorB a ua).trans ((div_le_one pos.2).mp atA))
  have strict : u < a := by
    rcases ua.eq_or_lt with e|e
    · subst a
      exact False.elim (lt_irrefl _ rise)
    · exact e
  have inc := zRising (zConvex n hr) strict ab rise
  rw [zScale n hr b,zScale n hr a]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (dec ab.le) (zPos hn hr b).2.le)
    (div_lt_div_of_pos_left pos.1 pos.2 inc)

/-- General single crossing test. Strict inequalities hold on both
entire sides of the root, on the half-line starting at the anchor. -/
theorem zSingle (hn : 4 ≤ n) (hr : 0 < r) (dec : Antitone (zObs n r))
    (init : zNull n r u < B) (floorB : ∀ x, u ≤ x → B ≤ zObs n r x)
    (later : ∃ b, u < b ∧ nScore b n < 1) :
    ∃ a : ℝ, u < a ∧ nScore a n = 1 ∧
      (∀ t : ℝ, u ≤ t → t < a → 1 < nScore t n) ∧
      (∀ t : ℝ, a < t → nScore t n < 1) ∧
      StrictAntiOn (fun t => nScore t n) (Set.Ici a) := by
  have start : 1 < nScore u n := by
    rw [zScale n hr,one_lt_div (zPos hn hr u).2]
    exact init.trans_le (floorB _ le_rfl)
  obtain ⟨b,ub,last⟩ := later
  obtain ⟨v,⟨uv,_⟩,eq⟩ := intermediate_value_Ioo' ub.le
    (nScoreContinuous (by omega : 3 ≤ n)).continuousOn (show (1:ℝ) ∈ Set.Ioo _ _ from ⟨last,start⟩)
  have right (t : ℝ) (gt : v < t) : nScore t n < 1 :=
    (zAfter hn hr dec init floorB uv.le gt eq.le).trans_eq eq
  refine ⟨v,uv,eq,?_,right,?_⟩
  · intro t ut tv
    by_contra! no
    exact (zAfter hn hr dec init floorB ut tv no).not_ge (no.trans eq.ge)
  · intro i hi j _ ij
    have iv : v ≤ i := hi
    exact zAfter hn hr dec init floorB (uv.le.trans iv) ij
      (iv.eq_or_lt.elim (fun e => e ▸ eq.le) (fun lt => (right i lt).le))

#print axioms zRising
#print axioms zAfter
#print axioms zSingle
end Pairing.Work.Growth
