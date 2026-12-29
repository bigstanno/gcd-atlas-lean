import ANExact
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

theorem anNegative {t : alTab} (hn : 4 ≤ n) (hd : 1 ≤ d)
    (ok : alValid n t = true)
    (bad : ((n-1)*(n-2)*alD^2)*alUpper (n-1) d t.z <
      alLower (n-1) d t.x * alLower (n-1) 1 t.y) :
    afPart (n-1) (alTime t) d < 0 := by
  let R := (n-1)*(n-2)*alD^2
  have eq : (R:ℝ) = (alD:ℝ)^2 * ahPop n := by
    unfold R ahPop
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,mul_comm]
  have x := (alTabX ok d).1
  have y := (alTabY ok).1
  have z := (alTabZ ok d).2
  have v : (R:ℝ)* alUpper (n-1) d t.z <
      (alLower (n-1) d t.x : ℝ)*alLower (n-1) 1 t.y := by exact_mod_cast bad
  have h := lt_of_le_of_lt (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg R))
    (v.trans_le (mul_le_mul x y (by positivity) ((Nat.cast_nonneg _).trans x)))
  rw [eq] at h
  have scale : 0 < (alD:ℝ) := by unfold alD; norm_num
  have b : alBr n d (alTime t) < 0 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (alD:ℝ)^4)
    unfold alBr
    linarith only [h]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg (ahPopPos hn).le
    (by positivity : 0 ≤ ((n:ℝ)^(alTime t))^6))
  rw [mul_zero,(alExact hn d _).1]
  exact mul_neg_of_pos_of_neg (afJPos (alTimePos ok) hd) b

#print axioms anNegative
end Pairing.Work.Growth
