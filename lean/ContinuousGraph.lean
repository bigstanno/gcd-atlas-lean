import Refine
import Multipliers
import Mathlib.Topology.Order.IntermediateValue
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Coef
set_option maxHeartbeats 3000000
variable {β : Type*} {h b c : β → ℝ} {a : ℝ}
lemma Nice.dom4 (g : Nice h b c) (ha : 2≤a) (al : a≤4) (i : β) :
    ‖c i*b i^a‖ ≤ 131072*(h i)^(-(2:ℝ)) := by
  have hi : 0<h i := by linarith [g.h1 i]
  have cp := g.cp i
  have bp := g.bp i
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have p : b i^a ≤ (16:ℝ)^4 * (h i)^(-(2:ℝ)) := by
    apply (Real.rpow_le_rpow bp.le (g.bu i) (by linarith : 0≤a)).trans
    rw [Real.div_rpow (by norm_num) hi.le,div_eq_mul_inv,← Real.rpow_neg hi.le]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤16) al using 1
      norm_num [Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le (g.h1 i) (by linarith)
  apply (mul_le_mul (g.cu i) p (by positivity) (by norm_num)).trans
  exact le_of_eq (by ring)
lemma Nice.summ4 (g : Nice h b c) (ha : 2≤a) (al : a≤4) :
    Summable (fun i => c i*b i ^ a) :=
  .of_norm_bounded (g.sum.mul_left 131072) (g.dom4 ha al)
lemma Nice.pos4 (g : Nice h b c) (ha : 2≤a) (al : a≤4) (j : β) (pos : 0<c j) :
    0 < val b c a := by
  have k (i : β) := Real.rpow_pos_of_pos (g.bp i) a
  exact (mul_pos pos (k j)).trans_le ((g.summ4 ha al).le_tsum j (fun i _ => mul_nonneg (g.cp i) (k i).le))

lemma Nice.cts (g : Nice h b c) (ha : 2<a) (hu : a<4) : ContinuousAt (val b c) a := by
  apply tendsto_tsum_of_dominated_convergence (g.sum.mul_left 131072)
  · intro i
    exact ((tendsto_const_nhds (x:=b i)).rpow tendsto_id (Or.inl (g.bp i).ne')).const_mul _
  filter_upwards [lt_mem_nhds ha,gt_mem_nhds hu] with t l u
  exact g.dom4 l.le u.le
end Pairing.Coef
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3500000
variable {p q i j n : ℕ} {a : ℝ}
def T (p : ℕ) (a : ℝ) := (p:ℝ)^(a-1)/K a
lemma tc (hp : 0<p) (ha : 2<a) (hu : a<4) : ContinuousAt (T p) a := by
  have s := colN.pos4 ha.le hu.le 0 (by norm_num [one])
  have e := edgeN.pos4 ha.le hu.le (1,0) (by norm_num [reduced,Coef.j])
  have t := triN.pos4 ha.le hu.le (1,0) (by norm_num [Coef.off])
  have v := peakN.pos4 ha.le hu.le 0 (by norm_num [one])
  have u : ContinuousAt K a := ((triN.cts ha hu).add ((peakN.cts ha hu).const_mul 2)).div
    ((edgeN.cts ha hu).mul (colN.cts ha hu)) (mul_pos e s).ne'
  have kp : 0<K a := div_pos (add_pos t (mul_pos (by norm_num) v)) (mul_pos e s)
  exact (continuousAt_const.rpow (continuousAt_id.sub_const (1:ℝ)) (Or.inl (by positivity : (p:ℝ)≠0))).div u kp.ne'
lemma kernelC (hi : 0 < i) (hj : 0 < j) : Continuous (fun a => kernel a i j) := by
  have h := Nat.gcd_pos_of_pos_left j hi
  exact continuous_const.rpow continuous_id (fun _ => Or.inl (by positivity))
lemma gainC (hn : 3≤n) : Continuous (gain n) := by
  have u (i j : Fin (n-1)) : Continuous (fun a => net n a i j) := kernelC (Nat.succ_pos _) (Nat.succ_pos _)
  have v (i j : Fin (n-1)) : Continuous (fun a => arms n a i j) :=
    (kernelC (by omega : 0<n) (Nat.succ_pos _)).mul (kernelC (by omega : 0<n) (Nat.succ_pos _))
  have g {f : ℝ → Fin (n-1) → Fin (n-1) → ℝ} (h : ∀ i j,Continuous (fun a => f a i j)) (i j : Fin (n-1)) :
      Continuous (fun a => Board.off (f a) i j) := by
    by_cases e : i=j
    · simp [Board.off,e,continuous_const]
    simpa [Board.off,e] using h i j
  have y : Continuous (fun a => shuffled (net n a) (arms n a) 1) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (g u i j).mul (g v i j)
  have e : Continuous (fun a => total (net n a)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => g u i j
  have z : Continuous (fun a => total (arms n a)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => g v i j
  have h : 2≤n-1 := by omega
  unfold gain
  simp_rw [observed h]
  apply (continuous_const.mul y).div ((e.div_const _).mul z)
  intro a
  have el : 0<total (net n a) := posTotal h (fun i j => kernelPositive a (Nat.succ_pos _) (Nat.succ_pos _))
  have lp (i : Fin (n-1)) : 0<leg n a i := kernelPositive a (by omega) (Nat.succ_pos _)
  have zl : 0<total (arms n a) := posTotal h (fun i j => mul_pos (lp i) (lp j))
  exact (mul_pos (div_pos el (by positivity)) zl).ne'
#print axioms gainC
#print axioms tc
end Pairing.Work
