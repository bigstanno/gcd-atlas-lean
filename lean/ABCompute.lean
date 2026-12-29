import ABPeel
import ABEnclose
import ABScore
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

def acPower (x : ℕ) : ℕ := Nat.gcd x (x.minFac ^ 10)

def acEval (m : ℕ) (up : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x =>
    if Nat.ble x 1 then 0 else
    m / acPower x * (acD x.minFac + up.toNat) + acEval m up k (x / x.minFac)

def acR (m x : ℕ) (up : Bool) := acEval m up 10 x
def acCert (m : ℕ) (up : Bool) : Bool := acCheck m (acFlo acR m) (acTlo m) up

theorem acGood : (List.range 1024).all (fun x =>
    Nat.beq (Nat.gcd (x/acPower x) x.minFac) 1 || Nat.ble x 1) = true := by decide +kernel

theorem acPowerSpec (x : ℕ) (hx : 1 < x) (hb : x < 1024) :
    Nat.Coprime (x/acPower x) x.minFac := by
  have u := List.all_eq_true.mp acGood x (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at u
  exact u.resolve_right (by omega)

theorem acEvalBox (m k x : ℕ) (hx : 0 < x) (sz : x < 2^(k+1)) (hb : x < 1024) :
    (acEval m false k x:ℝ)*acStep ≤ abGRow m (x-1) ∧
    abGRow m (x-1) ≤ (acEval m true k x:ℝ)*acStep := by
  induction k generalizing x with
  | zero =>
    norm_num at sz
    have e : x = 1 := by omega
    subst x
    simp [acEval,abGRow,abG]
  | succ k ih =>
    by_cases h : x ≤ 1
    · have e : x = 1 := by omega
      subst x
      simp [acEval,abGRow,abG]
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have dv := Nat.minFac_dvd x
    have p := Nat.div_pos (Nat.le_of_dvd hx dv) hp.pos
    have u := Nat.div_lt_self hx hp.one_lt
    have z : x / x.minFac < 2^(k+1) := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]
      rw [pow_succ] at sz
      exact lt_of_lt_of_le sz (Nat.mul_le_mul_left _ hp.two_le)
    have l := ih _ p z (by omega)
    have g : x.minFac ∣ acPower x :=
      Nat.dvd_gcd dv (dvd_pow_self _ (by norm_num : 10 ≠ 0))
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right x (x.minFac ^ 10))
    rw [acPeel m x x.minFac (acPower x) hx hp (Nat.gcd_dvd_left _ _) g
      (acPowerSpec x (by omega) hb) ⟨a,ha⟩]
    have w := acDBox hp.pos
    have n := Nat.cast_nonneg (α:=ℝ) (m/acPower x)
    simp only [acEval, Nat.ble_eq, ite_eq_right h, Bool.toNat_false, Bool.toNat_true,
      Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_mul]
    constructor
    · linarith only [l.1, mul_le_mul_of_nonneg_left w.1 n]
    · linarith only [l.2, mul_le_mul_of_nonneg_left w.2 n]

theorem acCertified (hm : 2 ≤ m) (hb : m < 1024) (up : Bool) (test : acCert m up = true) :
    if up then abC m < 41/25 else 41/25 < abC m := by
  refine acScore hm (acFlo acR m) (acTlo m) (fun i hi =>
    acFloBox acR m i hi ?_) (acTloBox m) up test
  exact acEvalBox m 10 (i+1) (by omega) (by norm_num; omega) (by omega)

#print axioms acCertified
end Pairing.Work.Growth
