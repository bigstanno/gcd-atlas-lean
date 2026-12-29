import ALBoxes
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {n d : ℕ} {t : alTab}

/-- Truncation on a lower bound is justified by the sign of the target. -/
private theorem alSubLo {u v : ℕ} {z : ℝ} (hp : 0 ≤ z)
    (h : (u:ℝ) - v ≤ z) : ((u-v:ℕ):ℝ) ≤ z := by
  rcases le_total v u with le | le
  · rwa [Nat.cast_sub le]
  · rwa [Nat.sub_eq_zero_of_le le,Nat.cast_zero]

private theorem alSubHi {u v : ℕ} {z : ℝ}
    (h : z ≤ (u:ℝ) - v) : z ≤ ((u-v:ℕ):ℝ) := by
  rcases le_total v u with le | le
  · rwa [Nat.cast_sub le]
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero]
    exact h.trans (sub_nonpos.mpr (by exact_mod_cast le))

private theorem alRealSigns (hn : 4 ≤ n) (d : ℕ) {a : ℝ} (ap : 0 < a) :
    ahPop n ≤ alX n 1 a ∧ ahPop n ≤ alY n a ∧ alX n d a ≤ alZ n d a ∧
    0 ≤ alX n d a ∧ 0 ≤ alZ n 1 a + ahPop n - alX n 1 a - alY n a := by
  have m : ahPop n = ∑ _k ∈ acPairs (n-1), (1:ℝ) := by simp [ahCard hn]
  have pos (k : Fin (n-1) × Fin (n-1)) : 0 ≤ alMask d k * (alA n k)^a := by
    apply mul_nonneg
    · unfold alMask
      split <;> norm_num
    · exact zero_le_one.trans (Real.one_le_rpow (alAone k) ap.le)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [m,alXs,alMask,one_dvd,and_self,ite_true,one_mul]
    exact sum_le_sum fun k _ => Real.one_le_rpow (alAone k) ap.le
  · rw [m,alYs]
    exact sum_le_sum fun k _ => Real.one_le_rpow (alBone k) ap.le
  · rw [alXs,alZs]
    exact sum_le_sum fun k _ => le_mul_of_one_le_right (pos k)
      (Real.one_le_rpow (alBone k) ap.le)
  · rw [alXs]
    exact sum_nonneg fun k _ => pos k
  · have p := (alRp hn (le_refl 1) ap le_rfl).1.1
    simp only [alP,ite_true] at p
    exact nonneg_of_mul_nonneg_right p (ahPopPos hn)

/-- Transfer the integer boxes to the two nonnegative parts, with the same scale D⁵. -/
theorem alBox (hn : 4 ≤ n) (hd : 1 ≤ d) (hi : d ≤ n-1) (ok : alValid n t = true) :
    (alLoP n d t:ℝ) ≤ (alD:ℝ)^5 * alP n d (alTime t) ∧
    (alD:ℝ)^5 * alN n d (alTime t) ≤ (alHiN n d t:ℝ) := by
  let R := (n-1)*(n-2)*alD^2
  have r : (R:ℝ) = (alD:ℝ)^2 * ahPop n := by
    unfold R ahPop
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,mul_comm]
  have a := alTimePos ok
  obtain ⟨xpos,ypos,zpos,xnonneg,center⟩ := alRealSigns hn d a
  have x := (alTabX ok d).2
  have y := (alTabY ok).2
  have z := (alTabZ ok d).1
  have v : (alD:ℝ)^2 * (alY n (alTime t)-ahPop n) ≤ ((alUpper (n-1) 1 t.y-R:ℕ):ℝ) := by
    apply alSubHi
    rw [r,mul_sub]
    exact sub_le_sub_right y _
  have vp := mul_nonneg (sq_nonneg (alD:ℝ)) (sub_nonneg.mpr ypos)
  by_cases e : d=1
  · subst d
    have u : (alD:ℝ)^2 * (alX n 1 (alTime t)-ahPop n) ≤
        ((alUpper (n-1) 1 t.x-R:ℕ):ℝ) := by
      apply alSubHi
      rw [r,mul_sub]
      exact sub_le_sub_right x _
    have w : ((alLower (n-1) 1 t.z+R-(alUpper (n-1) 1 t.x+alUpper (n-1) 1 t.y):ℕ):ℝ)
        ≤ (alD:ℝ)^2 * (alZ n 1 (alTime t)+ahPop n-alX n 1 (alTime t)-alY n (alTime t)) := by
      apply alSubLo (mul_nonneg (sq_nonneg _) center)
      rw [Nat.cast_add,Nat.cast_add,r,mul_sub,mul_sub,mul_add,sub_add_eq_sub_sub]
      exact sub_le_sub (sub_le_sub (add_le_add_left z _) x) y
    simp only [alLoP,alHiN,alP,alN,ite_true,Nat.cast_mul,Nat.cast_pow]
    constructor
    · have h := mul_le_mul_of_nonneg_left w
        (show 0 ≤ (alD:ℝ)*(R:ℝ) by positivity)
      rw [r] at h
      rw [show ((↑(n-1:ℕ):ℝ) * ↑(n-2:ℕ)) * (alD:ℝ)^2 = (alD:ℝ)^2 * ahPop n from by simpa only [R,Nat.cast_mul,Nat.cast_pow] using r]
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left (mul_le_mul u v vp (Nat.cast_nonneg _))
        (Nat.cast_nonneg (α:=ℝ) alD)
      unfold R at h
      linarith only [h]
  · obtain ⟨jlo,jhi⟩ := alTabJ ok hd hi
    have p : 0 ≤ (d:ℝ)^(2*alTime t)-1 :=
      sub_nonneg.mpr (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
    have l : ((alDigit t.j (d-1)-alD:ℕ):ℝ) ≤ (alD:ℝ)*((d:ℝ)^(2*alTime t)-1) := by
      apply alSubLo (mul_nonneg (Nat.cast_nonneg _) p)
      rw [mul_sub,mul_one]
      exact sub_le_sub_right jlo _
    have u : (alD:ℝ)*((d:ℝ)^(2*alTime t)-1) ≤ ((alDigit t.j (d-1)+1-alD:ℕ):ℝ) := by
      apply alSubHi
      rw [Nat.cast_add,Nat.cast_one,mul_sub,mul_one]
      exact sub_le_sub_right jhi _
    have w : ((alLower (n-1) d t.z - alUpper (n-1) d t.x:ℕ):ℝ)
        ≤ (alD:ℝ)^2 * (alZ n d (alTime t) - alX n d (alTime t)) := by
      apply alSubLo (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr zpos))
      rw [mul_sub]
      exact sub_le_sub z x
    simp only [alLoP,alHiN,alP,alN,e,ite_false,Nat.cast_mul,Nat.cast_pow]
    constructor
    · have h := mul_le_mul (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) R))
        w (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p) (Nat.cast_nonneg _))
      rw [r] at h
      rw [show ((↑(n-1:ℕ):ℝ) * ↑(n-2:ℕ)) * (alD:ℝ)^2 = (alD:ℝ)^2 * ahPop n from by simpa only [R,Nat.cast_mul,Nat.cast_pow] using r]
      linarith only [h]
    · have h := mul_le_mul (mul_le_mul u x (mul_nonneg (sq_nonneg _) xnonneg)
        (Nat.cast_nonneg _)) v vp (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      unfold R at h
      linarith only [h]

#print axioms alBox
end Pairing.Work.Growth
