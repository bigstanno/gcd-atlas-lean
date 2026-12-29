import Core03
open Atlas Arrival Filter Set
open scoped Topology

namespace Study03
set_option maxHeartbeats 2400000

def acc (m : ℕ) (f : ℕ → ℕ) := ((List.range m).map f).sum
def count (m : ℕ) (f : ℕ → ℕ → ℕ) :=
  acc m fun i => acc m fun j => if i=j then 0 else f i j
def B : ℕ := 1000000000000
def K (u : Bool) (i j : ℕ) :=
  B * Nat.gcd (i+1) (j+1)^2 / ((i+1)*(j+1)) + u.toNat
def testQ (u : Bool) (m : ℕ) :=
  count m fun i j => K u i j * K u i m * K u j m
def testE (u : Bool) (m : ℕ) :=
  count m (K u) * count m (fun i j => K u i m * K u j m)

noncomputable section
def between (lo hi : ℕ) (v : ℝ) := (lo:ℝ) ≤ v ∧ v ≤ hi
lemma times {a b c d : ℕ} {x y : ℝ} (u : between a b x) (v : between c d y) :
    between (a*c) (b*d) (x*y) := by
  unfold between
  push_cast
  have hx := le_trans (Nat.cast_nonneg a) u.1
  have hy := le_trans (Nat.cast_nonneg c) v.1
  exact ⟨mul_le_mul u.1 v.1 (Nat.cast_nonneg _) hx,mul_le_mul u.2 v.2 hy (Nat.cast_nonneg _)⟩

lemma kernelB (i j : ℕ) : between (K false i j) (K true i j) (B * kernel 1 i j) := by
  let d := (i+1)*(j+1)
  let a := B * Nat.gcd (i+1) (j+1)^2
  have dp : 0 < d := by unfold d;positivity
  have eq : (B:ℝ)*kernel 1 i j = (a:ℝ)/d := by
    rw [kernelValue, ← mul_div_assoc]
    simp [a,d,size]
  rw [eq]
  have pd : 0 < (d:ℝ) := by positivity
  change (↑(a/d+0):ℝ) ≤ (a:ℝ)/d ∧ (a:ℝ)/d ≤ ↑(a/d+1)
  rw [Nat.add_zero,le_div_iff₀ pd,div_le_iff₀ pd]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a d,by rw [mul_comm];exact_mod_cast (Nat.lt_mul_div_succ a dp).le⟩

lemma castAcc (m : ℕ) (f : ℕ → ℕ) :
    (acc m f:ℝ) = ∑ i ∈ Finset.range m, (f i:ℝ) := by
  have h : ∑ i ∈ Finset.range m, f i = acc m f := by
    rw [show Finset.range m = (List.range m).toFinset by ext; simp]
    exact List.sum_toFinset f (List.nodup_range (n:=m))
  rw [← h,Nat.cast_sum]

lemma sumB (m : ℕ) {f g : ℕ → ℕ} {v : ℕ → ℝ} (h : ∀ i, between (f i) (g i) (v i)) :
    between (acc m f) (acc m g) (∑ i ∈ Finset.range m, v i) := by
  unfold between
  rw [castAcc,castAcc]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩

lemma pairB (m : ℕ) {f g : ℕ → ℕ → ℕ} {v : ℕ → ℕ → ℝ} (c : ℝ)
    (h : ∀ i j, between (f i j) (g i j) (c*v i j)) :
    between (count m f) (count m g) (c*pairs m v) := by
  unfold pairs count
  simp only [Finset.mul_sum]
  refine sumB m (fun i => sumB m (fun j => ?_))
  by_cases e : i=j
  · simp [e,between]
  · simpa [e] using h i j

lemma boundQ (m : ℕ) : between (testQ false m) (testQ true m) ((B:ℝ)^3 * observed m) := by
  rw [observed_eq]
  apply pairB
  intro i j
  convert times (times (kernelB i j) (kernelB i m)) (kernelB j m) using 1
  unfold V;ring

lemma boundE (m : ℕ) : between (testE false m) (testE true m)
    ((B:ℝ)^3 * (edges 1 m * cross m (V m))) := by
  rw [edges_eq,cross_eq]
  have a := pairB m (v:=kernel 1) B kernelB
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
    (m:ℝ)*((m:ℝ)-1)*expected m = edges 1 m * cross m (V m) := by
  have hp : 1 < (m:ℝ) := by exact_mod_cast (show 1<m by omega)
  have ne : (m:ℝ)-1 ≠ 0 := by linarith
  unfold expected
  field_simp
end
def direct (n : ℕ) : Bool :=
  let m := n-1
  if rev n then decide (m*(m-1)*testQ true m < testE false m)
  else decide (testE true m < m*(m-1)*testQ false m)

theorem direct_ok (n : ℕ) (hn : 4 ≤ n) (pass : direct n = true) : verdict n := by
  let m := n-1
  have hm : 2 ≤ m := by unfold m;omega
  have h : 1 < (m:ℝ) := by exact_mod_cast (show 1<m by omega)
  have scale : 0 < (B:ℝ)^3 * ((m:ℝ)*(m-1)) := by
    have : (0:ℝ)<B := by norm_num [B]
    have hm' : (0:ℝ)<m-1 := by linarith
    positivity
  have q := times (show between (m*(m-1)) (m*(m-1)) ((m:ℝ)*(m-1)) by
    simp [between,Nat.cast_sub (show 1≤m by omega)]) (boundQ m)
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
end Study03

