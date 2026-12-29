import PIdentity
import NFixed
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {m n : ℕ} {r : ℝ}

/-- Common rescaling by the largest allowed observed triangle weight. -/
def zObs (n : ℕ) (r a : ℝ) := nShuffle a (n-1) 1 / r^a

def zNull (n : ℕ) (r a : ℝ) :=
  (∑ σ, nShuffle a (n-1) σ / r^a) / Fintype.card (Perm (Fin (n-1)))

theorem zPos (hn : 4 ≤ n) (hr : 0 < r) (a : ℝ) :
    0 < zObs n r a ∧ 0 < zNull n r a := by
  have h : 2 ≤ n-1 := by omega
  exact ⟨div_pos (pShufflePos h _ a) (by positivity),
    div_pos (sum_pos (fun i _ => div_pos (pShufflePos h i a) (by positivity)) univ_nonempty)
      (by positivity)⟩

theorem zScale (n : ℕ) (hr : 0 < r) (a : ℝ) :
    nScore a n = zObs n r a / zNull n r a := by
  unfold nScore zObs zNull
  rw [← sum_div,div_right_comm _ (r^a) (Fintype.card (Perm (Fin (n-1))):ℝ),div_div_div_cancel_right₀ (by positivity : r^a ≠ 0)]

theorem zNullOne (n : ℕ) (r : ℝ) :
    zNull n r 1 = Study03.permutationMean (n-1) / r := by
  unfold zNull
  rw [Real.rpow_one,← sum_div,div_right_comm]
  rfl

def zAtom {m : ℕ} (σ : Perm (Fin m)) (i j : Fin m) : ℝ :=
  Arrival.kernel 1 i j * (Arrival.kernel 1 (σ i) m * Arrival.kernel 1 (σ j) m)

theorem zAtomPos (σ : Perm (Fin m)) (i j : Fin m) : 0 < zAtom σ i j :=
  mul_pos (Study03.kn _ _) (mul_pos (Study03.kn _ _) (Study03.kn _ _))

theorem zExpand (hr : 0 < r) (a : ℝ) (σ : Perm (Fin m)) :
    nShuffle a m σ / r^a =
    ∑ i, ∑ j, if i=j then 0 else (zAtom σ i j / r)^a := by
  unfold nShuffle Study03.shuffled
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [e,Study03.off]
  simp only [Study03.off,ite_eq_right e,ite_eq_right (σ.injective.ne e)]
  rw [Real.div_rpow (zAtomPos _ _ _).le hr.le,zAtom,
    Real.mul_rpow (Study03.kn _ _).le (mul_nonneg (Study03.kn _ _).le (Study03.kn _ _).le),
    Real.mul_rpow (Study03.kn _ _).le (Study03.kn _ _).le]
  simp only [Halves.power a]

theorem zAntitone (hr : 0 < r)
    (cap : ∀ i j : Fin (n-1), i ≠ j → zAtom 1 i j ≤ r) : Antitone (zObs n r) := by
  intro a b ab
  unfold zObs
  rw [zExpand hr,zExpand hr]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · rename_i ne
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos (zAtomPos _ _ _) hr)
      ((div_le_one hr).mpr (cap _ _ ne)) ab

private theorem zConvexPow {v : ℝ} (h : 0 < v) :
    ConvexOn ℝ Set.univ (fun a : ℝ => v^a) := by
  refine ⟨convex_univ,?_⟩
  intro a _ b _ c d pc pd he
  simp only [smul_eq_mul,Real.rpow_def_of_pos h]
  rw [show Real.log v * (c*a+d*b) = c*(Real.log v*a)+d*(Real.log v*b) by ring]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) pc pd he

theorem zConvex (n : ℕ) (hr : 0 < r) : ConvexOn ℝ Set.univ (zNull n r) := by
  refine ⟨convex_univ,?_⟩
  intro a _ b _ c d pc pd he
  unfold zNull
  simp only [smul_eq_mul,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  rw [zExpand hr,zExpand hr,zExpand hr,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split
  · simp
  · exact (zConvexPow (div_pos (zAtomPos σ i j) hr)).2 (Set.mem_univ a)
      (Set.mem_univ b) pc pd he

#print axioms zPos
#print axioms zScale
#print axioms zNullOne
#print axioms zAtomPos
#print axioms zExpand
#print axioms zAntitone
#print axioms zConvex
end Pairing.Work.Growth
