import ZConvex
import ZSix

noncomputable section
namespace Pairing.Work.Growth
open Board Study03
set_option maxHeartbeats 3200000

private theorem zOddCells {l t : ℕ} (hl : 3 ≤ l) (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    2 ≤ zObs (t*l) (unit3 l) a := by
  have lt : 2*t<t*l := by nlinarith
  refine zTwo a ha (t*l) (t-1) (2*t-1) l (by omega) (by omega) (by omega) (by omega) ?_
  exact Study03.hit (a:=t) (b:=t) (c:=t) (by omega) ht (by omega) (by omega)
    (by omega) dvd_rfl (dvd_mul_left _ _) dvd_rfl (dvd_mul_right _ _)
    (dvd_mul_left _ _) (dvd_mul_right _ _) (by ring)

private theorem zFourCells {t : ℕ} (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    2 ≤ zObs (4*t) (unit3 2) a := by
  refine zTwo a ha (4*t) (t-1) (2*t-1) 2 (by omega) (by omega) (by omega) (by omega) ?_
  exact Study03.hit (a:=t) (b:=t) (c:=2*t) (by omega) ht (by omega) (by omega)
    (by omega) dvd_rfl (dvd_mul_left _ _) dvd_rfl (dvd_mul_left _ _) dvd_rfl
    ⟨2,by ring⟩ (by ring)

/-- Powered version of Study03.witness. The normalized observed sum
has six contributions of size at least one when n ≡ 2 mod 4 and two
such contributions otherwise, uniformly in the nonnegative exponent. -/
theorem zFloor {n : ℕ} (hn : 145 ≤ n) (a : ℝ) (ha : 0 ≤ a) :
    2 * (Study03.mult n : ℝ) ≤ zObs n (Study03.unit3 (Study03.ell n)) a := by
  by_cases f : n%4=0
  · have ns : ¬special n := by unfold special; omega
    have w := zFourCells (show 0<n/4 by omega) a ha
    rw [show 4*(n/4)=n by omega] at w
    simpa [mult,ns,ellFour hn f] using w
  have l := ellOther hn f
  obtain ⟨t,ht⟩ := Nat.minFac_dvd (part n)
  have e : t*ell n = part n := by rw [mul_comm]; exact ht.symm
  have tp : 0<t := by
    have := (partB hn).1
    by_contra! h
    rw [show t=0 by omega,zero_mul] at e
    omega
  by_cases s : special n
  · have w : 6 ≤ zObs (2*(t*ell n)) (unit3 (ell n)) a := by
      rw [Nat.mul_comm t (ell n)]
      exact zSix l tp a ha
    rw [e,show 2*part n=n by simp [part,s]; unfold special at s; omega] at w
    norm_num [mult,s]
    exact w
  · have w := zOddCells l tp a ha
    rw [e] at w
    simpa [mult,part,s] using w

#print axioms zFloor
end Pairing.Work.Growth
