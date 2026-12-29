import Calculus
open Set Filter
open scoped Topology
noncomputable section
namespace Atlas.Euler
def E (r x : ℝ) := -primF r x + f r x / 2 - g r x / 12
def err (r x : ℝ) := k r x / 12
def atN (n : ℕ) : ℝ := (n:ℝ)+1
lemma atPos (n : ℕ) : 0 < atN n := by unfold atN; positivity

lemma prefixBox {r : ℝ} (p : 0 < r) (b : r ≠ 1) (n m : ℕ) (le : n ≤ m) :
    Box (harmonic r m + E r (atN m))
      (harmonic r n + E r (atN n) + err r (atN n)) (harmonic r n + E r (atN n)) := by
  have aux : harmonic r n + E r (atN n) + err r (atN n) ≤
      harmonic r m + E r (atN m) + err r (atN m) ∧
      harmonic r m + E r (atN m) ≤ harmonic r n + E r (atN n) := by
    induction m,le using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ i _ ih =>
      have c := cell (atPos i) p b
      have eq : harmonic r (i+1) = harmonic r i + f r (atN i) := by
        unfold harmonic; rw [Finset.sum_range_succ]; rfl
      rw [eq,show atN (i+1) = atN i + 1 by simp [atN]]
      simp only [R,one_pow,one_mul] at c
      unfold E err at *
      constructor <;> linarith [c.1,c.2,ih.1,ih.2]
  have h : err r (atN m) ≤ 0 := by
    have := atPos m
    unfold err k f
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (by positivity))
      (by norm_num)
  exact ⟨by linarith [aux.1],aux.2⟩

lemma zBox {r : ℝ} (hr : 1 < r) (n : ℕ) :
    Box (zetaPos r) (harmonic r n + E r (atN n) + err r (atN n))
      (harmonic r n + E r (atN n)) := by
  have top : Tendsto atN atTop atTop := tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ atN n by simp [atN])) tendsto_natCast_atTop_atTop
  have van (u : ℝ) (hu : 0 < u) : Tendsto (fun i => f u (atN i)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hu).comp top
  have he : Tendsto (fun m => E r (atN m)) atTop (𝓝 0) := by
    have h := (((van (r-1) (by linarith)).div_const (1-r)).neg.add
      ((van r (by linarith)).div_const 2)).sub
      (((van (r+1) (by linarith)).const_mul (-r)).div_const 12)
    simpa [E,primF,g] using h
  have lim : Tendsto (fun m => harmonic r m + E r (atN m)) atTop (𝓝 (zetaPos r)) := by
    simpa only [add_zero,harmonic,zetaPos] using ((seriesSum hr).hasSum.tendsto_sum_nat.add he)
  have h := prefixBox (zero_lt_one.trans hr) hr.ne' n
  exact ⟨ge_of_tendsto lim (eventually_atTop.2 ⟨n,fun m hm => (h m hm).lower⟩),
    le_of_tendsto lim (eventually_atTop.2 ⟨n,fun m hm => (h m hm).upper⟩)⟩
end Atlas.Euler
