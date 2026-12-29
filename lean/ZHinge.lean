import ZMoment
import ZLaplace
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

open MeasureTheory

variable {a b c C : ℝ} {n m : ℕ}
attribute [local irreducible] zAtom nScore

/-- A finite sum of squared positive parts of the log triangle weights. -/
def zCut (σ : Perm (Fin m)) (t : ℝ) :=
  ∑ i, ∑ j, if i=j then (0:ℝ) else (max (Real.log (zAtom σ i j)-t) 0)^2

def zGap (n : ℕ) (t : ℝ) :=
  zCut (1 : Perm (Fin (n-1))) t -
    (∑ σ : Perm (Fin (n-1)), zCut σ t) / Fintype.card (Perm (Fin (n-1)))

theorem zCutMoment (base : ∀ x : ℝ,
    ZMoment a (fun t => max (x-t) 0 ^ 2) (C*Real.exp (a*x))) (σ : Perm (Fin m)) :
    ZMoment a (zCut σ) (C * nShuffle a m σ) := by
  have eq := zExpand (by norm_num : (0:ℝ) < 1) a σ
  simp only [Real.one_rpow,div_one] at eq
  rw [eq,mul_sum]
  simp only [mul_sum]
  unfold zCut
  apply zMomentSum
  intro i
  apply zMomentSum
  intro j
  by_cases e : i=j
  · simp [e,ZMoment]
  · simp only [ite_eq_right e,Real.rpow_def_of_pos (zAtomPos σ i j)]
    rw [mul_comm (Real.log _) a]
    exact base _

theorem zGapMoment (n : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ZMoment a (zGap n) (C * (zObs n 1 a - zNull n 1 a)) := by
  obtain ⟨C,p,base⟩ := zLaplace ha
  have h (σ : Perm (Fin (n-1))) : ZMoment a (zCut σ) (C * nShuffle a (n-1) σ) :=
    zCutMoment base σ
  refine ⟨C,p,?_⟩
  have r := zMomentSub (h 1) (zMomentSum h) (Fintype.card (Perm (Fin (n-1))))
  unfold zObs zNull
  simp only [Real.one_rpow,div_one,mul_sub,← mul_div_assoc,mul_sum]
  exact r

theorem zGapEarlier (hn : 4 ≤ n) (ha : 0 < a) (ab : a ≤ b)
    (left : ∀ t, t ≤ c → 0 ≤ zGap n t) (right : ∀ t, c ≤ t → zGap n t ≤ 0)
    (above : 1 < nScore b n) : 1 < nScore a n := by
  obtain ⟨C,p,fa⟩ := zGapMoment n ha
  obtain ⟨D,q,fb⟩ := zGapMoment n (ha.trans_le ab)
  have r : (0:ℝ) < 1 := zero_lt_one
  rw [zScale n r, one_lt_div (zPos hn r b).2] at above
  have pos := zEarlier fa fb (mul_pos q (sub_pos.mpr above)) ab left right
  rw [zScale n r, one_lt_div (zPos hn r a).2]
  exact sub_pos.mp (pos_of_mul_pos_right pos p.le)

#print axioms zCutMoment
#print axioms zGapMoment
#print axioms zGapEarlier
end Pairing.Work.Growth
