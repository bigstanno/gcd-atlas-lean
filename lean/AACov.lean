import AALinear

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000

/-- Covariance of the old edge log with the sum of the two incoming logs,
    multiplied by the number m(m-1) of distinct ordered pairs. -/
def aaCov (m : ℕ) :=
  Study03.total (m:=m) (fun i j => Real.log (Arrival.kernel 1 i j) *
    (Real.log (Arrival.kernel 1 i m) + Real.log (Arrival.kernel 1 j m))) -
  Study03.total (m:=m) (fun i j => Real.log (Arrival.kernel 1 i j)) / (m:ℝ) *
    (Study03.total (m:=m) (fun i j =>
      Real.log (Arrival.kernel 1 i m) + Real.log (Arrival.kernel 1 j m)) / ((m:ℝ)-1))

variable {m : ℕ}

private def aaCovOld (i j : Fin m) := Real.log (Arrival.kernel 1 i j)
private def aaCovLeg (i j : Fin m) :=
  Real.log (Arrival.kernel 1 i m) + Real.log (Arrival.kernel 1 j m)

private def aaCovFixed (m : ℕ) (x : ℝ) :=
  Study03.total (m:=m) (fun i j => (x + aaCovOld i j)^2) +
  Study03.total (m:=m) (fun i j => aaCovLeg i j ^ 2 + 2*x*aaCovLeg i j)

private theorem aaCovExpand (σ : Perm (Fin m)) (x : ℝ)
    (h : ∀ i j, -Real.log (zAtom σ i j) ≤ x) :
    zCut σ (-x) = aaCovFixed m x + 2 * Study03.shuffled aaCovOld aaCovLeg σ := by
  rw [aaCovFixed,← Study03.reindex (fun i j => aaCovLeg i j ^ 2 + 2*x*aaCovLeg i j) σ]
  unfold zCut Study03.total Study03.shuffled
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [Study03.off,e]
  · have up : 0 ≤ Real.log (zAtom σ i j) - -x := by linarith only [h i j]
    simp only [Study03.off,ite_eq_right e,ite_eq_right (σ.injective.ne e),max_eq_left up]
    rw [zAtom, Real.log_mul (Study03.kn _ _).ne' (mul_pos (Study03.kn _ _) (Study03.kn _ _)).ne',
      Real.log_mul (Study03.kn _ _).ne' (Study03.kn _ _).ne']
    unfold aaCovOld aaCovLeg
    ring

private theorem aaCovIdentity (m : ℕ) :
    Study03.shuffled aaCovOld aaCovLeg (1 : Perm (Fin m)) =
      Study03.total (m:=m) (fun i j => aaCovOld i j * aaCovLeg i j) := by
  unfold Study03.shuffled Study03.total
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j <;> simp [Study03.off,e]

private theorem aaCovMean (hm : 2 ≤ m) (x : ℝ)
    (h : ∀ (σ : Perm (Fin m)) i j, -Real.log (zAtom σ i j) ≤ x) :
    (∑ σ : Perm (Fin m), zCut σ (-x)) / Fintype.card (Perm (Fin m)) =
      aaCovFixed m x + 2 * (Study03.total (m:=m) aaCovOld / (m:ℝ) *
        (Study03.total (m:=m) aaCovLeg / ((m:ℝ)-1))) := by
  have cp : 0 < (Fintype.card (Perm (Fin m)) : ℝ) := by positivity
  have eq := fun σ => aaCovExpand σ x (h σ)
  simp_rw [eq]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    ← Study03.uniform hm aaCovOld aaCovLeg]
  field_simp

/-- Once every hinge is active, the old-edge and leg square terms cancel.
    Only the change in the mixed product survives averaging. -/
theorem aaCovFrom {n : ℕ} (hn : 4 ≤ n) (x : ℝ)
    (h : ∀ (σ : Perm (Fin (n-1))) i j, -Real.log (zAtom σ i j) ≤ x) :
    zGap n (-x) = 2 * aaCov (n-1) := by
  have hm : 2 ≤ n-1 := by omega
  rw [zGap,aaCovMean hm x h,aaCovExpand 1 x (h 1),aaCovIdentity]
  unfold aaCovOld aaCovLeg aaCov
  ring

/-- The squared hinge gap eventually equals twice the unnormalized
    covariance, for every fixed graph with at least four vertices. -/
theorem aaCovTail {n : ℕ} (hn : 4 ≤ n) :
    ∃ B : ℝ, ∀ x : ℝ, B ≤ x → zGap n (-x) = 2 * aaCov (n-1) := by
  let f (r : Perm (Fin (n-1)) × Fin (n-1) × Fin (n-1)) :=
    -Real.log (zAtom r.1 r.2.1 r.2.2)
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  refine ⟨B,fun x hx => aaCovFrom hn x ?_⟩
  intro σ i j
  have b : f (σ,i,j) ≤ B := hB (Set.mem_range_self _)
  exact b.trans hx

#print axioms aaCovFrom
#print axioms aaCovTail
end Pairing.Work.Growth
