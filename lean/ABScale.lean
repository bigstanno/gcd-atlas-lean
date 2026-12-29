import ABBase

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 800000

/-- Use a tangent bound on log at the square root of the cutoff.
This works on the entire tail, including the first integer. -/
theorem abScale {m : ℕ} (hm : 1023 ≤ m) :
    let L := Real.log (↑(m+1 : ℕ) : ℝ)
    7*L^2 + 6*L + 2 ≤ (38/100:ℝ)*m := by
  let n : ℝ := ↑(m+1 : ℕ)
  have hn : (1024:ℝ) ≤ n := by
    dsimp only [n]; exact_mod_cast (show 1024 ≤ m+1 by omega)
  have hn0 : 0 < n := by linarith
  have hn1 : n = (m:ℝ)+1 := by simp [n]
  let x := Real.sqrt n / 32
  have hx : 1 ≤ x := by
    have hs : 32 ≤ Real.sqrt n :=
      (Real.le_sqrt (by norm_num) hn0.le).mpr (by linarith)
    dsimp only [x]; linarith
  have hxx : x^2 = n/1024 := by
    dsimp only [x]; rw [div_pow, Real.sq_sqrt hn0.le]; norm_num
  have hlog : Real.log n ≤ 7*x := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt n / 32 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hn0.le,
      show (32:ℝ) = 2^5 by norm_num, Real.log_pow] at h
    norm_num at h
    dsimp only [x] at hx ⊢
    linarith only [h, hx, Real.log_two_lt_d9]
  have hsq : (Real.log n)^2 ≤ (7*x)^2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ n)) hlog _
  have hx2 : x ≤ x^2 := by nlinarith
  change 7*(Real.log n)^2 + 6*Real.log n + 2 ≤ (38/100:ℝ)*m
  linarith only [hlog, hsq, hx, hx2, hxx, hn, hn1]

/-- The contribution with both divisibility tests equal to 2.
The floor bound also covers even values of m. -/
theorem abParity {m : ℕ} (hm : 1023 ≤ m) :
    (22/100:ℝ)*(m:ℝ)^3 ≤ 4 * (Real.log 2 * ((m/2 : ℕ):ℝ)) * Real.log 2 *
      ((m:ℝ)*((m/2 : ℕ):ℝ) - ((m/2 : ℕ):ℝ) * ((m/2 : ℕ):ℝ)) := by
  let k : ℝ := ↑(m/2 : ℕ)
  have hk : (49/100:ℝ)*m ≤ k := by
    have h : (49:ℝ)*m ≤ 100*k := by
      dsimp only [k]; exact_mod_cast (show 49*m ≤ 100*(m/2) by omega)
    linarith
  have hc : (1/2:ℝ)*m ≤ (m:ℝ)-k := by
    have h : 2*k ≤ (m:ℝ) := by
      dsimp only [k]; exact_mod_cast (show 2*(m/2) ≤ m by omega)
    linarith
  have hl : (69/100:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl0 : 0 ≤ Real.log 2 := by linarith
  have hc0 : 0 ≤ (m:ℝ)-k := by linarith [show (0:ℝ) ≤ m by positivity]
  have hk0 : 0 ≤ k := by positivity
  calc
    _ ≤ 4 * ((69/100:ℝ) * (49/100*m)) * (69/100) * ((49/100*m) * (1/2*m)) := by
      linarith only [show (0:ℝ) ≤ (m:ℝ)^3 by positivity]
    _ ≤ 4 * (Real.log 2 * k) * Real.log 2 * (k * ((m:ℝ)-k)) := by gcongr
    _ = _ := by dsimp only [k]; ring

#print axioms abScale
#print axioms abParity
end Pairing.Work.Growth
