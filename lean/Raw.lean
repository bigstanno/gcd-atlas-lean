import Tail
open Set Filter
noncomputable section
namespace Atlas.Euler
def Z (r : ℝ) (n : ℕ) := zetaPos r - harmonic r n
def B (s : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, term s i
def adj (s c : ℝ) (n : ℕ) := c * Z (s+1) n + Z (2*s) n / (1-s) -
  Z (2*s+1) n / 2 - s * Z (2*s+2) n / 12

lemma zSum {r : ℝ} (hr : 1 < r) (n : ℕ) :
    HasSum (fun i => f r (atN (i+n))) (Z r n) :=
  (hasSum_nat_add_iff' n).mpr (seriesSum hr).hasSum

lemma shift (s c : ℝ) {x : ℝ} (p : 0 < x) :
    (c - E s x)*f (s+1) x =
    c*f (s+1) x + f (2*s) x/(1-s) - f (2*s+1) x/2 - s*f (2*s+2) x/12 := by
  have h (a b : ℝ) : f a x * f b x = f (a+b) x := by
    unfold f; rw [← Real.rpow_add p]; congr 1; ring
  have h1 := h (s-1) (s+1)
  have h2 := h s (s+1)
  have h3 := h (s+1) (s+1)
  rw [show s-1+(s+1)=2*s by ring] at h1
  rw [show s+(s+1)=2*s+1 by ring] at h2
  rw [show s+1+(s+1)=2*s+2 by ring] at h3
  unfold E primF g
  rw [← h1,← h2,← h3]; ring

lemma adjSum {s : ℝ} (hs : s ∈ strip) (c : ℝ) (n : ℕ) :
    HasSum (fun i => (c - E s (atN (i+n)))*f (s+1) (atN (i+n))) (adj s c n) := by
  have a := hs.1
  apply (((((zSum (by linarith : 1<s+1) n).mul_left c).add
    ((zSum (by linarith : 1<2*s) n).div_const (1-s))).sub
    ((zSum (by linarith : 1<2*s+1) n).div_const 2)).sub
    (((zSum (by linarith : 1<2*s+2) n).mul_left s).div_const 12)).congr_fun
  intro i; exact shift s c (atPos _)

lemma rawBox {s : ℝ} (hs : s ∈ strip) (n : ℕ) :
    Box (Box.raw s)
      (B s n + adj s (harmonic s n + E s (atN n) + err s (atN n)) n)
      (B s n + adj s (harmonic s n + E s (atN n)) n) := by
  have a := hs.1
  have ht : Summable (term s) := Summable.of_nonneg_of_le
    (fun i => by unfold term harmonic; positivity) (term_bound hs)
    ((seriesSum (by linarith : 1<2*s)).mul_left _)
  have actual : HasSum (fun i => harmonic s (i+n)*f (s+1) (atN (i+n)))
      (Box.raw s - B s n) := by
    apply ((hasSum_nat_add_iff' n).mpr ht.hasSum).congr_fun
    intro i; unfold f atN term; rw [show -(s+1) = -s-1 by ring]
  have h (i : ℕ) := prefixBox (by linarith : 0<s) hs.2.ne n (i+n) (by omega)
  have nn (i : ℕ) : 0 ≤ f (s+1) (atN (i+n)) := by
    have := atPos (i+n); unfold f; positivity
  constructor
  · rw [add_comm,← le_sub_iff_add_le]
    exact hasSum_le (fun i => mul_le_mul_of_nonneg_right (by linarith [(h i).lower]) (nn i))
      (adjSum hs _ n) actual
  · rw [add_comm,← sub_le_iff_le_add]
    exact hasSum_le (fun i => mul_le_mul_of_nonneg_right (by linarith [(h i).upper]) (nn i))
      actual (adjSum hs _ n)
#print axioms rawBox
end Atlas.Euler
