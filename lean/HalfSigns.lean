import HalfCore
open Atlas Arrival Filter Set Study03
open scoped Topology

namespace Halves
set_option maxHeartbeats 3200000

noncomputable section

lemma kernelB (i j : ℕ) : between (K false i j) (K true i j) (B * kernel s i j) := by
  let a := B^2 * Nat.gcd (i+1) (j+1)^6
  let d := ((i+1)*(j+1))^3
  let r := Nat.sqrt (a/d)
  have dp : 0<d := by unfold d;positivity
  have e : ((B:ℝ)*kernel s i j)^2 = (a:ℝ)/d := by
    rw [mul_pow,sqK,kernelValue]
    unfold a d size
    push_cast
    rw [div_pow,← pow_mul,← mul_div_assoc]
  have l : (r:ℝ)^2 ≤ (a:ℝ)/d := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
    exact_mod_cast ((Nat.le_div_iff_mul_le dp).mp (by simpa [sq,r] using Nat.sqrt_le (a/d)))
  have u : (a:ℝ)/d ≤ (↑(r+1):ℝ)^2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<d)).mpr
    have h : a/d < (r+1)^2 := by simpa [sq,r] using Nat.lt_succ_sqrt (a/d)
    exact_mod_cast (Nat.div_lt_iff_lt_mul dp |>.mp h).le
  have h := kp i j
  rw [← e] at l u
  change (↑(r+0):ℝ) ≤ (B:ℝ)*kernel s i j ∧ (B:ℝ)*kernel s i j ≤ ↑(r+1)
  rw [Nat.add_zero]
  constructor <;> apply le_of_sq_le_sq <;> first | assumption | positivity
lemma boundQ (m : ℕ) : between (testQ false m) (testQ true m) ((B:ℝ)^3 * observed m) := by
  rw [observed_eq]
  apply pairB
  intro i j
  convert times (times (kernelB i j) (kernelB i m)) (kernelB j m) using 1
  unfold V;ring

lemma boundE (m : ℕ) : between (testE false m) (testE true m)
    ((B:ℝ)^3 * (edges s m * cross m (V m))) := by
  rw [edges_eq,cross_eq]
  have a := pairB m (v:=kernel s) B kernelB
  have b := pairB m (f:=fun i j => K false i m * K false j m)
    (g:=fun i j => K true i m * K true j m) (v:=fun i j => V m i * V m j)
    ((B:ℝ)^2) (by
      intro i j
      convert times (kernelB i m) (kernelB j m) using 1
      unfold V;ring)
  unfold testE
  convert times a b using 1
  ring

lemma scaleE {m : ℕ} (h : 2 ≤ m) :
    (m:ℝ)*((m:ℝ)-1)*expected m = edges s m * cross m (V m) := by
  have hp : 1 < (m:ℝ) := by exact_mod_cast (show 1<m by omega)
  have ne : (m:ℝ)-1 ≠ 0 := by linarith
  unfold expected
  field_simp
end
theorem direct_ok (n : ℕ) (hn : 4 ≤ n) (pass : direct n = true) : verdict n := by
  let m := n-1
  have hm : 2 ≤ m := by unfold m;omega
  have h : 1 < (m:ℝ) := by exact_mod_cast (show 1<m by omega)
  have scale : 0 < (B:ℝ)^3 * ((m:ℝ)*(m-1)) := by
    have : (0:ℝ)<B := by norm_num [B]
    have hm' : (0:ℝ)<m-1 := by linarith
    positivity
  have q := times (show between (m*(m-1)) (m*(m-1)) ((m:ℝ)*(m-1)) by
    simp [Study03.between,Nat.cast_sub (show 1≤m by omega)]) (boundQ m)
  have e := boundE m
  rw [← scaleE hm] at e
  unfold verdict
  unfold direct at pass
  dsimp only at pass
  split_ifs at pass ⊢
  · have r : (↑(m*(m-1)*testQ true m):ℝ) < testE false m := by exact_mod_cast of_decide_eq_true pass
    apply (mul_lt_mul_iff_right₀ scale).mp
    change _ * observed m < _ * expected m
    linarith only [q.2,r,e.1]
  · have r : (testE true m:ℝ) < ↑(m*(m-1)*testQ false m) := by exact_mod_cast of_decide_eq_true pass
    apply (mul_lt_mul_iff_right₀ scale).mp
    change _ * expected m < _ * observed m
    linarith only [q.1,r,e.2]
#print axioms direct_ok
end Halves



