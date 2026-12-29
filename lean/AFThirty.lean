import AFThirtyPass
noncomputable section
namespace Pairing.Work.Growth
open Finset Equiv Board
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

theorem afMax : ∀ a ∈ afP, afO a ≤ 400400100 := by
  have h : afP.all (fun a => decide (afO a ≤ 400400100)) = true := by decide +kernel
  simpa using h

theorem afOfX {y : ℕ} (hy : y ∈ acXs 29) : ∃ a ∈ afP, afO a = y := by
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hy
  have ij : i ≠ j := (mem_filter.mp h).2
  refine ⟨(i,j),?_,acSquareExact 29 i j⟩
  exact List.mem_flatMap.mpr ⟨i,by simp, List.mem_map.mpr
    ⟨j,List.mem_filter.mpr ⟨by simp,decide_eq_true (Ne.symm ij)⟩,rfl⟩⟩

attribute [local irreducible] aaG acNum acDenom acXs acYs afP afO

/-- Beyond the early band, the only observed square at which positivity
can fail is the largest one. -/
theorem afLate {y : ℕ} (hy : y ∈ acXs 29) (lo : 144 < y) (hi : y < 400400100) :
    0 < aaG 29 (Real.log y) := by
  have yp := acXsPos hy
  obtain ⟨a,ha,ay⟩ := afOfX hy
  have h := afSupport a ha
  rw [ay] at h
  obtain ⟨b,c⟩ := (h.resolve_left lo.not_ge).resolve_right hi.ne
  exact afBand (aaLogBox yp).1 (aaLogBox yp).2 b c

theorem afNoLate : ¬ adRemaining 3 5 := by
  rintro ⟨y,hy,z,hz,lo,yz,ny,pz⟩
  change y ∈ acXs 29 at hy
  change z ∈ acYs 29 at hz
  have pos := (acPos (m:=29) (by decide) (acYsPos hz)).mpr pz
  obtain ⟨w,hw,zw⟩ := (acInside pos).2
  obtain ⟨d,hd,rfl⟩ := acFromX.mp hw
  have zd : z < d := Nat.cast_lt.mp ((Real.log_lt_log_iff
    (Nat.cast_pos.mpr (acYsPos hz)) (Nat.cast_pos.mpr (acXsPos hd))).mp zw)
  obtain ⟨a,ha,rfl⟩ := afOfX hd
  have up := (yz.trans zd).trans_le (afMax a ha)
  exact (afLate hy lo up).not_ge ((acNeg (m:=29) (by decide) (acXsPos hy)).mpr ny).le

/-- The graph on thirty labels crosses level one exactly once on x > 0. -/
theorem afUnique30 : ∃! x : ℝ, 0 < x ∧ nScore x 30 = 1 :=
  adUnique (p:=3) (q:=5) (by decide) (by decide) le_rfl (by decide) afNoLate

#print axioms afLate
#print axioms afNoLate
#print axioms afUnique30
end Pairing.Work.Growth
