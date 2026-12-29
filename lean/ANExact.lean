import ANReindex
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

def anX (r : ℕ) (a : ℝ) := ahQ (r+1) (ahPower 1 a)
def anLine (n g : ℕ) (a : ℝ) (i : ℕ) :=
  ahPower 1 (2*a) i * (Nat.gcd (g*(i+1)) n : ℝ)^(2*a)
def anZ (n r g : ℕ) (a : ℝ) := ahQ (r+1) (anLine n g a)
def anScale (n d : ℕ) (a : ℝ) := ((n:ℝ)/(d:ℝ))^(2*a)
def anRate (d : ℕ) (a : ℝ) := afJ a d / (d:ℝ)^(2*a)
def anGain (n r g d : ℕ) (a : ℝ) :=
  anScale n d a * anZ n r g a - ahV n a * anX r a

theorem anQScale (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    ahQ m (fun i => c * f i) = c^2 * ahQ m f := by
  rw [ahQFin,ahQFin,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem anPower (hd : 1 ≤ d) (n i : ℕ) (s : ℝ) :
    ahPower n s (d*(i+1)-1) = ((n:ℝ)/d)^s * ahPower 1 s i := by
  have dp : 1 ≤ d*(i+1) := Nat.mul_pos hd (Nat.succ_pos i)
  rw [ahPower,ahPower, Nat.cast_sub dp, Nat.cast_mul, Nat.cast_add_one,
    Nat.cast_one,sub_add_cancel,← Real.mul_rpow (by positivity) (by positivity)]
  rw [div_mul_eq_div_div,one_div,div_eq_mul_inv ((n:ℝ)/d)]

theorem anXScale (hd : 1 ≤ d) (n : ℕ) (a : ℝ) :
    ahQ n (ahX n d a) = anScale n d a * anX ((n-1)/d) a := by
  rw [anReindex hd _ (by intro i h; simp [ahX,h])]
  have e : (fun i => ahX n d a (d*(i+1)-1)) =
      fun i => ((n:ℝ)/d)^a * ahPower 1 a i := by
    funext i
    have dp : 1 ≤ d*(i+1) := Nat.mul_pos hd (Nat.succ_pos i)
    rw [ahX, Nat.sub_add_cancel dp,ite_eq_left (dvd_mul_right _ _),anPower hd]
  rw [e,anQScale,anX,anScale,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,mul_comm a]

theorem anZScale (hd : 1 ≤ d) (n : ℕ) (a : ℝ) :
    ahQ n (ahL n d a (2*a)) =
    (anScale n d a)^2 * anZ n ((n-1)/d) (Nat.gcd d n) a := by
  rw [anReindex hd _ (by intro i h; simp [ahL,h])]
  have e : (fun i => ahL n d a (2*a) (d*(i+1)-1)) =
      fun i => anScale n d a * anLine n (Nat.gcd d n) a i := by
    funext i
    have dp : 1 ≤ d*(i+1) := Nat.mul_pos hd (Nat.succ_pos i)
    rw [ahL, Nat.sub_add_cancel dp,ite_eq_left (dvd_mul_right _ _),anPower hd,
      anLine, anScale, anGcd (d:=d) (n:=n) _ rfl, mul_assoc]
  rw [e,anQScale,anZ]

/-- The same two finite sums describe every index in a fixed (r,g) class. -/
theorem anExact (hn : 4 ≤ n) (hd : 1 ≤ d) (a : ℝ) :
    ((n:ℝ)^a)^4 * afPart (n-1) a d =
      anRate d a * anGain n ((n-1)/d) (Nat.gcd d n) d a := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  apply mul_left_cancel₀ (show ((n:ℝ)^a)^2 ≠ 0 by positivity)
  rw [← mul_assoc,← pow_add,show 2+4=6 by decide,ahScale hn,anXScale hd,anZScale hd]
  unfold anGain anRate anScale
  rw [Real.div_rpow np.le dp.le,two_mul,Real.rpow_add np,Real.rpow_add dp]
  field_simp

#print axioms anExact
end Pairing.Work.Growth
