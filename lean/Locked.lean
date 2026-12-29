import Crossing
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace Arrival
def rest (q : ℕ) (g : ℕ → ℝ) := sumTo g q - g q
def row (s : ℝ) (q : ℕ) := rest q (kernel s q)
def other (s : ℝ) (q : ℕ) := rest q (v s q)
def pairs (s : ℝ) (q : ℕ) := other s q ^ 2 - rest q (fun i => v s q i ^ 2)
def locked (s : ℝ) (q : ℕ) :=
  2*v s q q * row s q * other s q / (2*(q:ℝ)) +
    (edges s (M q) - 2 * row s q) * pairs s q / (2*(q:ℝ)) / (2*(q:ℝ)-1)
lemma restEq (q : ℕ) {x y : ℕ → ℝ} (h : ∀ i, i < M q → i ≠ q → x i = y i) :
    rest q x = rest q y := by unfold rest; rw [replaceSum h]; ring
lemma restMul (q : ℕ) (x : ℕ → ℝ) (k : ℝ) :
    rest q (fun i => k*x i) = k*rest q x := by simp only [rest,sumTo,← Finset.mul_sum,mul_sub]

lemma rowEq (s : ℝ) {q : ℕ} (hp : Nat.Prime (q+1)) :
    row s q = powN q s * (harmonic s (M q) - powN q s) := by
  rw [row,restEq q (y:=fun i => powN q s * powN i s)
    (by intro i hi ne; rw [kernel,geomOne s hp hi ne,mul_one]),restMul]
  rfl
lemma rowZero {s : ℝ} (hs : s ∈ strip) : Tendsto (row s) along (𝓝 0) := by
  have a := hs.1
  have v := vanish (by linarith : 0<2*s-1)
  have y := vanish (by linarith : 0<2*s)
  have h := harmLim hs
  have t := (((h.comp topM).const_mul ((2:ℝ)^(1-s))).mul v).sub y
  rw [mul_zero,sub_zero] at t
  apply (t.mono_left (show along ≤ atTop from inf_le_left)).congr'
  filter_upwards [primes] with q hq
  rw [rowEq s hq.1,Function.comp_apply,twice]
  have id : powN q (1-s) * powN q (2*s-1) = powN q s := by
    rw [combine]; congr 1; ring
  have e : (2:ℝ)^(1-s) * (2:ℝ)^(-(1-s)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero]
  rw [← square s q]
  calc
    _ = ((2:ℝ)^(1-s)*2^(-(1-s))) * harmonic s (M q) * (powN q (1-s)*powN q (2*s-1))
        - powN q s^2 := by ring
    _ = _ := by rw [e,id]; ring

def W (s : ℝ) (q : ℕ) := rest q (base s)
def U (s : ℝ) (q : ℕ) := W s q ^ 2 - rest q (diag s)
lemma wNorm {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun q => W s q * powN q (1-s)) along (𝓝 (coeff s)) := by
  have h := (baseLim hs).sub (vanish zero_lt_one)
  rw [sub_zero] at h
  apply (h.mono_left (show along ≤ atTop from inf_le_left)).congr'
  filter_upwards [primes] with q hq
  rw [W,rest,(oldq hq.1 hq.2 s).1,sub_mul,combine,show s+(1-s)=1 by ring]

lemma uZero {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun q => U s q / size q) along (𝓝 0) := by
  have a := hs.1
  have l := ((wNorm hs).pow 2).mul ((vanish (by linarith : 0<2*s-1)).mono_left
    (show along ≤ atTop from inf_le_left))
  have r := (((diagLim hs).sub (vanish (by linarith : 0<2*s))).mul (vanish zero_lt_one))
  have t := l.sub (r.mono_left (show along ≤ atTop from inf_le_left))
  rw [mul_zero,mul_zero,sub_zero] at t
  apply t.congr'
  filter_upwards [primes] with q hq
  have x : powN q (1-s)^2 * powN q (2*s-1) = powN q 1 := by
    rw [square,combine,show 2*(1-s)+(2*s-1)=1 by ring]
  rw [U,rest,show diag s q = (base s q)^2 by rfl,(oldq hq.1 hq.2 s).1,square,
    mul_pow,mul_assoc _ (powN q (1-s)^2),x,inverse]; ring

lemma exactLock (s : ℝ) {q : ℕ} (hp : Nat.Prime (q+1)) :
    norm s q * locked s q =
    2 * row s q * (W s q * powN q (1-s)) * (size q / (2*(q:ℝ))) +
    (edges s (M q) / M q * ((M q:ℝ)/(2*(q:ℝ)-1)) - 2 * row s q / (2*(q:ℝ)-1)) *
      (U s q / size q) * (size q / (2*(q:ℝ))) := by
  have first : size (M q)^s * other s q = W s q := by
    rw [other,← restMul]; exact restEq q (fun _ hi ne => ordinary s hp hi ne)
  have second : norm s q * pairs s q = U s q := by
    rw [pairs,mul_sub,norm,← mul_pow,first,← restMul]
    unfold U
    congr 1
    apply restEq
    intro i hi ne
    rw [← mul_pow,show size (M q)^s*v s q i = base s i from ordinary s hp hi ne,diag]
  have third : powN q (1-s)*size q = size q^s := by
    change size q^(-(1-s))*size q = _
    rw [← Real.rpow_add_one (sizePos q).ne',show -(1-s)+1=s by ring]
  have pq : (0:ℝ) < M q := by unfold M; positivity
  have ps := sizePos q
  rw [← second,← first]
  unfold locked norm
  have self : size (M q)^s*v s q q = size q^s := mainWeight s q
  have y : powN q (1-s) = size (M q)^s*v s q q / size q :=
    (eq_div_iff ps.ne').mpr (third.trans self.symm)
  rw [y]
  field_simp

lemma limLocked {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun q => norm s q * locked s q) along (𝓝 0) := by
  have nat : Tendsto (fun q : ℕ => (q:ℝ)) along atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have grow : Tendsto (fun q : ℕ => 2*(q:ℝ)-1) along atTop := by
    apply tendsto_atTop_mono' _ _ nat
    filter_upwards [primes] with q h
    have l : (2:ℝ) ≤ q := by exact_mod_cast h.2
    linarith
  have a : Tendsto (fun q : ℕ => size q/(2*(q:ℝ))) along (𝓝 (1/2)) := by
    have l := ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop nat)).div_const 2
    rw [add_zero] at l
    apply l.congr'
    filter_upwards [primes] with q h
    have p : (0:ℝ) < q := by exact_mod_cast (show 0 < q by have := h.2; omega)
    unfold size; field_simp
  have b : Tendsto (fun q : ℕ => (M q:ℝ)/(2*(q:ℝ)-1)) along (𝓝 1) := by
    have l := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop grow)
    rw [add_zero] at l
    apply l.congr'
    filter_upwards [primes] with q h
    have p : (2:ℝ) ≤ q := by exact_mod_cast h.2
    have p' : 0 < 2*(q:ℝ)-1 := by linarith
    unfold M; push_cast; field_simp; ring
  have left := ((((rowZero hs).const_mul 2).mul (wNorm hs)).mul a)
  have right := (((((edgeLimit hs).comp topM).mono_left
    (show along ≤ atTop from inf_le_left)).mul b).sub (((rowZero hs).const_mul 2).div_atTop grow))
  have t := left.add ((right.mul (uZero hs)).mul a)
  simp only [mul_zero,zero_mul,zero_add] at t
  apply t.congr'
  filter_upwards [primes] with q h
  exact (exactLock s h.1).symm

lemma locked_below {s : ℝ} (hs : s ∈ strip) :
    ∀ᶠ q in along, locked s q < Q s q := by
  filter_upwards [(limLocked hs).eventually_lt (limQ hs) (numerator_pos hs)] with q h
  exact (mul_lt_mul_iff_right₀ (normPos s q)).mp h
end Arrival
