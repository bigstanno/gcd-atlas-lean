import Fixed
namespace Atlas.Euler
def sums (a d : ℕ) : ℕ → Bin × Bin
  | 0 => ((0,0),(0,0))
  | n+1 =>
    let old := sums a d n
    let w := powerB (n+1) d a
    (sumB old.1 w,sumB old.2 (divB (prodB old.1 w) (n+1)))

lemma sumsOk (a d n : ℕ) :
    holds (sums a d n).1 (D*harmonic (dyadic a d) n) ∧
    holds (sums a d n).2 ((D:ℝ)^2 * B (dyadic a d) n) := by
  induction n with
  | zero => simp [sums,holds,harmonic,B]; exact Box.point _
  | succ n ih =>
    have w := powOk (Nat.succ_pos n) d a
    have one := ih.1.sumB w
    have two := ih.2.sumB ((ih.1.prodB w).divB (Nat.succ_pos n))
    simp only [sums]
    have hh (s : ℝ) : harmonic s (n+1) = harmonic s n + f s (atN n) := by
      unfold harmonic; rw [Finset.sum_range_succ]; rfl
    have bb (s : ℝ) : B s (n+1) = B s n + harmonic s n * f s (atN n) / atN n := by
      have pos := atPos n
      unfold B
      rw [Finset.sum_range_succ]
      unfold term f
      simp only [atN]
      rw [Real.rpow_sub (by positivity : 0 < (n:ℝ)+1),Real.rpow_one]
      ring
    rw [hh,bb,mul_add]
    constructor
    · simpa only [Nat.cast_succ,atN] using one
    · convert two using 1
      simp only [Nat.cast_succ,atN]
      ring

lemma unscale {p : Bin} {x c : ℝ} (h : holds p (c*x)) (hc : 0<c) :
    Box x (p.1/c) (p.2/c) := by
  constructor
  · exact (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact h.lower)
  · exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact h.upper)
end Atlas.Euler
