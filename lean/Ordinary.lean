import Finite
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace Arrival
def weight (s : ℝ) := (2:ℝ)^(2*s)
def par (s : ℝ) (i : ℕ) : ℝ := if i%2=0 then 1 else weight s
def w (s : ℝ) (i : ℕ) := par s i * powN i (2*s)
def full (s : ℝ) (p : Pair) := w s p.1*w s p.2*geom s p.1 p.2
def both (r : ℝ) (p : Pair) := powN p.1 r * powN p.2 r
def R (s : ℝ) := zetaPos (2*s)^2/zetaPos (4*s)
def total (s : ℝ) := (weight s * R s + (1-weight s)*ratio s)*((1-u2 s)*zetaPos (2*s)) +
  weight s ^ 2 * R s * (zetaPos (2*s) - (1-u2 s)*zetaPos (2*s))

set_option maxHeartbeats 1600000 in
lemma allSeries {s : ℝ} (hs : s ∈ strip) :
    HasSum (fun p : P => both (2*s) p.val) (R s) := by
  have a := hs.1
  have h : HasSum (fun i => powN i (2*s)) (zetaPos (2*s)) :=
    (seriesSum (show 1<2*s by linarith)).hasSum
  have nn : 0 ≤ fun i => powN i (2*s) := fun i => (pos i _).le
  have t : 1 < 4*s := by linarith
  unfold R
  rw [sq]
  apply primitiveSum (f := both (2*s)) (w := fun i => powN i (4*s)) (h.mul h (h.summable.mul_of_nonneg h.summable nn nn))
    (seriesSum t).hasSum (zero_lt_one.trans_le (zeta_bounds t).1)
  intro d p
  simp only [both,scale,powDil]
  have e := square (2*s) d
  rw [show 2*(2*s)=4*s by ring] at e
  change _ = _ * powN d (4*s)
  rw [← e]; ring

lemma parDil (s : ℝ) (d i : ℕ) :
    par s (dil d i) = if d%2=0 then par s i else weight s := by
  have h := Nat.odd_mul (m := d+1) (n := i+1)
  rw [← dil_succ] at h
  simp only [Nat.odd_iff] at h
  unfold par
  split_ifs <;> first | rfl | omega

lemma factor (s : ℝ) (p : P) :
    par s p.val.1 * par s p.val.2 * both (2*s) p.val =
    weight s * both (2*s) p.val + (1-weight s)*oddPair (2*s) p.val := by
  have h : p.val.1%2=0 ∨ p.val.2%2=0 := by
    by_contra! he
    have bad := Nat.dvd_gcd (show 2 ∣ p.val.1+1 by omega) (show 2 ∣ p.val.2+1 by omega)
    rw [show Nat.gcd (p.val.1+1) (p.val.2+1) = 1 from p.property] at bad
    omega
  unfold par both oddPair oddN
  split_ifs <;> first | ring1 | omega

lemma fullDil (s : ℝ) (p : P) (d : ℕ) :
    full s (scale d p.val) =
      (weight s * both (2*s) p.val + (1-weight s)*oddPair (2*s) p.val)*oddN (2*s) d +
      weight s ^ 2 * both (2*s) p.val * (powN d (2*s) - oddN (2*s) d) := by
  rw [← factor]
  simp only [full,w,scale,parDil,powDil,reduced,oddN,both]
  have h := cancel (2*s) d
  split
  · simp only [sub_self,mul_zero,add_zero]
    linear_combination (par s p.val.1 * par s p.val.2 * powN p.val.1 (2*s) *
      powN p.val.2 (2*s) * powN d (2*s)) * h
  · simp only [sub_zero,mul_zero,zero_add]
    linear_combination (weight s ^ 2 * powN p.val.1 (2*s) *
      powN p.val.2 (2*s) * powN d (2*s)) * h

lemma fullSeries {s : ℝ} (hs : s ∈ strip) : HasSum (full s) (total s) := by
  have a := hs.1
  have t : 1 < 2*s := by linarith
  have oz : HasSum (oddN (2*s)) ((1-u2 s)*zetaPos (2*s)) := by
    simpa only [u2,neg_mul] using oddSum t
  have z : HasSum (fun i => powN i (2*s)) (zetaPos (2*s)) := (seriesSum t).hasSum
  let F := full s ∘ splitPair
  let row (p : P) := (weight s * both (2*s) p.val + (1-weight s)*oddPair (2*s) p.val)*
    ((1-u2 s)*zetaPos (2*s)) + weight s ^ 2 * both (2*s) p.val *
    (zetaPos (2*s)-(1-u2 s)*zetaPos (2*s))
  have rows (p : P) : HasSum (fun d => F (p,d)) (row p) := by
    apply ((oz.mul_left _).add ((z.sub oz).mul_left _)).congr_fun
    exact fullDil s p
  have ht : HasSum row (total s) :=
    ((((allSeries hs).mul_left _).add ((oddSeries hs).mul_left _)).mul_right _).add
      (((allSeries hs).mul_left _).mul_right _)
  have nn : 0 ≤ F := by
    intro p
    change 0 ≤ full s (splitPair p)
    unfold full w par weight geom powN
    split_ifs <;> positivity
  have sm := (summable_prod_of_nonneg nn).2
    ⟨fun p => (rows p).summable,by simp_rw [fun p => (rows p).tsum_eq]; exact ht.summable⟩
  apply splitPair.hasSum_iff.mp
  rw [← (sm.hasSum.prod_fiberwise rows).unique ht]
  exact sm.hasSum
end Arrival
