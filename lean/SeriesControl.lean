import Window
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Coef
set_option maxHeartbeats 2300000
def j (i : ℕ) := (i:ℝ)+1
def part (i : ℕ) := (j i)^(-(2:ℝ))
lemma jp (i : ℕ) : 0 < j i := by unfold j;positivity
lemma sm : Summable part := by
  unfold part j
  simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (show -(2:ℝ)< -1 by norm_num))
def pair (i : ℕ × ℕ) := j i.1 * j i.2
lemma sm2 : Summable (fun i => (pair i)^(-(2:ℝ))) := by
  have u := sm.mul_of_nonneg sm (fun i => show 0≤part i by unfold part j;positivity)
    (fun i => show 0≤part i by unfold part j;positivity)
  apply u.congr
  intro i
  exact (Real.mul_rpow (jp _).le (jp _).le).symm

variable {β : Type*} {h b c : β → ℝ} {a : ℝ}
structure Nice (h b c : β → ℝ) : Prop where
  sum : Summable (fun i => h i ^ (-(2:ℝ)))
  h1 : ∀ i, 1≤h i
  cp : ∀ i, 0≤c i
  cu : ∀ i, c i≤2
  bp : ∀ i, 0<b i
  bu : ∀ i, b i≤16/h i

def val (b c : β → ℝ) (a : ℝ) := ∑' i, c i * b i ^ a
lemma Nice.dom (g : Nice h b c) (ha : 2≤a) (al : a≤3) (i : β) :
    ‖c i*b i^a‖ ≤ 8192*(h i)^(-(2:ℝ)) := by
  have hi : 0<h i := by linarith [g.h1 i]
  have cp := g.cp i
  have bp := g.bp i
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have p : b i^a ≤ (16:ℝ)^3 * (h i)^(-(2:ℝ)) := by
    apply (Real.rpow_le_rpow bp.le (g.bu i) (by linarith : 0≤a)).trans
    rw [Real.div_rpow (by norm_num) hi.le,div_eq_mul_inv,← Real.rpow_neg hi.le]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤16) al using 1
      norm_num [Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le (g.h1 i) (by linarith)
  apply (mul_le_mul (g.cu i) p (by positivity) (by norm_num)).trans
  exact le_of_eq (by ring)
lemma Nice.summ (g : Nice h b c) (ha : 2≤a) (al : a≤3) :
    Summable (fun i => c i*b i ^ a) :=
  .of_norm_bounded (g.sum.mul_left 8192) (g.dom ha al)
lemma Nice.pos (g : Nice h b c) (ha : 2≤a) (al : a≤3) (j : β) (pos : 0<c j) :
    0 < val b c a := by
  have k (i : β) := Real.rpow_pos_of_pos (g.bp i) a
  exact (mul_pos pos (k j)).trans_le ((g.summ ha al).le_tsum j (fun i _ => mul_nonneg (g.cp i) (k i).le))
lemma Nice.lim {ι : Type*} {f : Filter ι} {A : ι → ℝ}
    (g : Nice h b c) (l : Tendsto A f (𝓝 star)) :
    Tendsto (fun i => val b c (A i)) f (𝓝 (val b c star)) := by
  unfold val
  apply tendsto_tsum_of_dominated_convergence (g.sum.mul_left 8192)
  · intro i
    exact ((tendsto_const_nhds (x:=b i)).rpow l (Or.inl (g.bp i).ne')).const_mul _
  filter_upwards [l.eventually (lt_mem_nhds (show 2<star by linarith [starBounds.1])),
     l.eventually (gt_mem_nhds starBounds.2)] with n hn hu
  exact g.dom hn.le hu.le
#print axioms Nice.lim
end Pairing.Coef
