import ACControlBridge
noncomputable section
namespace Pairing.Work.Growth.AX
open Finset Equiv Board Filter
open scoped Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
attribute [local irreducible] aaG zGap zCut zAtom aaCov nScore acHigh acLow acXs

theorem allFromKnot {n : ℕ} (hn : 4 ≤ n)
    (knots : ∀ d ∈ acXs (n-1), acLow (n-1) d ≤ acHigh (n-1) d)
    {a b : ℝ} (ap : 0 < a) (ab : a ≤ b) (above : 1 < nScore b n) :
    1 < nScore a n := by
  let f := fun x : Perm (Fin (n-1)) × Fin (n-1) × Fin (n-1) =>
    Real.log (zAtom x.1 x.2.1 x.2.2)
  obtain ⟨c,hc⟩ := (Set.finite_range f).bddAbove
  have flat (t : ℝ) (ht : c ≤ t) : zGap n t = 0 := by
    have cut (σ : Perm (Fin (n-1))) : zCut σ t = 0 := by
      unfold zCut
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      have h : Real.log (zAtom σ i j) ≤ c := hc ⟨(σ,i,j),rfl⟩
      simp [max_eq_right (sub_nonpos.mpr (h.trans ht))]
    simp [zGap,cut]
  obtain ⟨d,hd⟩ := aaCovTail hn
  have pos (x : ℝ) : 0 ≤ aaG (n-1) x := by
    let u := min x (-c) - 1
    let v := max x d + 1
    have hleft : u < -c := sub_one_lt _ |>.trans_le (min_le_right _ _)
    have hright : d < v := (le_max_right _ _).trans_lt (lt_add_one _)
    have left : 0 ≤ aaG (n-1) u := by
      have e : (fun y => zGap n (-y)) =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
        filter_upwards [gt_mem_nhds hleft] with y hy
        exact flat _ (by change y < -c at hy; linarith)
      have w := ((aaGapSlope n u).congr_of_eventuallyEq e.symm).unique (hasDerivAt_const _ _)
      linarith
    have right : 0 ≤ aaG (n-1) v := by
      have e : (fun y => zGap n (-y)) =ᶠ[𝓝 v] fun _ => 2*aaCov (n-1) := by
        filter_upwards [lt_mem_nhds hright] with y hy
        exact hd _ (le_of_lt hy)
      have w := ((aaGapSlope n v).congr_of_eventuallyEq e.symm).unique (hasDerivAt_const _ _)
      linarith
    by_contra! neg
    obtain ⟨y,hy,_,_,gy⟩ := acAtKnot (acObsSet (n-1)) (aaG (n-1))
      (show u < x from (sub_one_lt _).trans_le (min_le_left _ _))
      (show x < v from (le_max_left _ _).trans_lt (lt_add_one _))
      left neg right (fun _ _ _ => acConcave)
    obtain ⟨k,hk,rfl⟩ := acFromX.mp hy
    have bound := knots k hk
    rw [acLowEq,acHighEq] at bound
    exact bound.not_gt ((acNeg (by omega) (acXsPos hk)).mp gy)
  have mono : Monotone (fun y => zGap n (-y)) :=
    monotone_of_hasDerivAt_nonneg (aaGapSlope n) fun x => mul_nonneg (by norm_num) (pos x)
  refine zGapEarlier hn ap ab (c:=c) ?_ (fun t ht => (flat t ht).le) above
  intro t ht
  have r := mono (neg_le_neg ht)
  simpa only [neg_neg,flat c le_rfl] using r

#print axioms allFromKnot
end Pairing.Work.Growth.AX

