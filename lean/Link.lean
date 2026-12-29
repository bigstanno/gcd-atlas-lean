import Sums
open Set
noncomputable section
namespace Atlas.Euler

def top (r x : ℝ) := -x/(1-r) + 1/2 + r/(12*x)
def bot (r x : ℝ) := top r x - r*(r+1)*(r+2)/(12*x^3)
lemma factors (r : ℝ) {x : ℝ} (p : 0<x) :
    E r x = f r x * top r x ∧ E r x + err r x = f r x * bot r x := by
  have h1 : f (r-1) x = f r x * x := by
    unfold f; rw [show -(r-1) = -r+1 by ring,Real.rpow_add_one p.ne']
  have ha (n : ℕ) : f (r+n) x = f r x / x^n := by
    unfold f; rw [show -(r+n) = -r-n by ring,Real.rpow_sub p,Real.rpow_natCast]
  have h2 := ha 1
  have h3 := ha 3
  norm_num at h2 h3
  unfold E primF g err k bot top
  rw [h1,h2,h3]
  constructor <;> ring

lemma zTail {r : ℝ} (hr : 1<r) (n : ℕ) :
    Box (Z r n) (f r (atN n)*bot r (atN n)) (f r (atN n)*top r (atN n)) := by
  have h := zBox hr n
  have e := factors r (atPos n)
  rw [← e.2,← e.1]
  unfold Z
  constructor <;> linarith [h.lower,h.upper]

def negC (s : ℝ) (n : ℕ) := -(harmonic s n + E s (atN n))
def negC' (s : ℝ) (n : ℕ) := -(harmonic s n + E s (atN n) + err s (atN n))
lemma negRange {s : ℝ} {n : ℕ} {a b c d : ℝ}
    (h : Box (harmonic s n) a b) (w : Box (f s (atN n)) c d)
    (ht : top s (atN n) ≤ 0) (hb : bot s (atN n) ≤ 0) :
    -b-c*top s (atN n) ≤ negC s n ∧ negC' s n ≤ -a-d*bot s (atN n) := by
  unfold negC negC'
  have e := factors s (atPos n)
  rw [add_assoc, e.2,e.1]
  constructor
  · linarith [h.upper,mul_le_mul_of_nonpos_right w.lower ht]
  · linarith [h.lower,mul_le_mul_of_nonpos_right w.upper hb]

lemma boundRaw {s : ℝ} (hs : s ∈ strip) {n : ℕ}
    {a b c d e f₁ g h i j k l : ℝ}
    (p : Box (B s n) a b)
    (u : c ≤ negC s n ∧ negC' s n ≤ d)
    (z1 : Box (Z (s+1) n) e f₁) (z2 : Box (Z (2*s) n) g h)
    (z3 : Box (Z (2*s+1) n) i j) (z4 : Box (Z (2*s+2) n) k l)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Box (Box.raw s) (a - d*f₁ + g/(1-s) - j/2 - s*l/12)
      (b - c*e + h/(1-s) - i/2 - s*k/12) := by
  have t := rawBox hs n
  have left := mul_le_mul u.2 z1.upper (he.trans z1.lower) hd
  have right := mul_le_mul u.1 z1.lower he (hc.trans u.1)
  have sp : 0 ≤ s := by linarith [hs.1]
  have div := div_le_div_of_nonneg_right z2.lower (sub_nonneg.mpr hs.2.le)
  have div' := div_le_div_of_nonneg_right z2.upper (sub_nonneg.mpr hs.2.le)
  unfold negC' at left
  unfold negC at right
  have ll := t.lower
  have uu := t.upper
  unfold adj at ll uu
  constructor
  · linarith only [ll,left,p.lower,div,z3.upper,mul_le_mul_of_nonneg_left z4.upper sp]
  · linarith only [uu,right,p.upper,div',z3.lower,mul_le_mul_of_nonneg_left z4.lower sp]

lemma zEval {r a b c d : ℝ} {n : ℕ} (hr : 1 < r)
    (h : Box (f r (atN n)) a b) (hb : 0 ≤ bot r (atN n))
    (hc : c ≤ a * bot r (atN n)) (hd : b * top r (atN n) ≤ d)
    (ht : 0 ≤ top r (atN n)) : Box (Z r n) c d := by
  have t := zTail hr n
  exact ⟨hc.trans ((mul_le_mul_of_nonneg_right h.lower hb).trans t.lower),
    t.upper.trans ((mul_le_mul_of_nonneg_right h.upper ht).trans hd)⟩

lemma zJoin {r a b c d : ℝ} {n : ℕ} (h : Box (harmonic r n) a b) (t : Box (Z r n) c d) :
    Box (zetaPos r) (a+c) (b+d) := by
  simpa [Z] using h.add t

lemma finite {a d n : ℕ} {s : ℝ} {p : Bin × Bin}
    (eq : s = dyadic a d) (cert : sums a d n = p) :
    Box (harmonic s n) (p.1.1/D) (p.1.2/D) ∧
    Box (B s n) (p.2.1/(D:ℝ)^2) (p.2.2/(D:ℝ)^2) := by
  subst s p
  have pos : 0 < (D:ℝ) := by norm_num [D]
  exact ⟨unscale (sumsOk a d n).1 pos,unscale (sumsOk a d n).2 (by positivity)⟩

lemma powEval {a d n : ℕ} {s : ℝ} {p : Bin}
    (eq : s = dyadic a d) (cert : powerB (n+1) d a = p) :
    Box (f s (atN n)) (p.1/D) (p.2/D) := by
  subst s p
  simpa only [Nat.cast_succ,Nat.succ_eq_add_one,atN,Nat.cast_add,Nat.cast_one] using
    unscale (powOk (Nat.succ_pos n) d a) (by norm_num [D])
end Atlas.Euler
