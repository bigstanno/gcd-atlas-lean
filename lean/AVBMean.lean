import AVMBase
import AVBBase

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

variable {p : ℕ}

def avbP (p : ℕ) := (p:ℝ)^(2/3:ℝ)

def avbG (p : ℕ) := ((p:ℝ)-1+avbP p)/p

def avbB (p d : ℕ) := if p ∣ d then avbP p else avbG p

def avbE (p : ℕ) : ℝ :=
  (avbG p ^ 2 * (1 - 1 / (p:ℝ)^(4/3:ℝ)) + (1 - 1 / (p:ℝ)^(2/3:ℝ))) /
    (1 - 1 / (p:ℝ)^2)

private theorem avbRatio (hd : 0 < d) (hh : 0 < h) :
    (d:ℝ) / Nat.lcm d h = (Nat.gcd d h:ℝ) / h := by
  have := Nat.lcm_pos hd hh
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast (Nat.gcd_mul_lcm d h).symm

private theorem avbPrimeFactor (hp : p.Prime) (d : ℕ) :
    avbB p d = 1 + afJ (1/3) p * ((Nat.gcd d p:ℝ) / p) := by
  have := hp.pos
  rw [avbB,avmJPrime hp (by norm_num : (0:ℝ)<1/3),show (2:ℝ)*(1/3)=2/3 by norm_num]
  split
  · rename_i h
    rw [Nat.gcd_eq_right h,div_self (by positivity),avbP]
    ring
  · rename_i h
    rw [(hp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one,Nat.cast_one,avbG,avbP]
    field_simp
    ring

theorem avbAProduct (hd : 0 < d) : avbA d = avbB 2 d * avbB 3 d := by
  have six : (6:ℕ).divisors = {1,2,3,6} := by
    ext h
    rw [Nat.mem_divisors]
    constructor
    · intro h6
      obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (show h ∣ 2*3 from h6.1)
      rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl <;>
        rcases (Nat.dvd_prime Nat.prime_three).mp hy with rfl | rfl <;> decide
    · intro h6
      simp only [mem_insert,mem_singleton] at h6
      rcases h6 with rfl|rfl|rfl|rfl <;> decide
  have ha : (0:ℝ) < 1/3 := by norm_num
  have cp : Nat.Coprime 2 3 := by decide
  rw [avbA,six,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_singleton,avbRatio hd (by decide),avbRatio hd (by decide),avbRatio hd (by decide),
    avbRatio hd (by decide),avmJOne ha,show (6:ℕ) = 2*3 by rfl,avmMul ha cp,
    cp.gcd_mul d, Nat.gcd_one_right,avbPrimeFactor Nat.prime_two,avbPrimeFactor Nat.prime_three]
  push_cast
  ring

private theorem avbJPower (hp : p.Prime) (k : ℕ) :
    afJ (1/3) (p^(k+1)) = avbP p * avbP p ^ k - avbP p ^ k := by
  have eq (r : ℕ) : (∑ j ∈ range (r+1), afJ (1/3) (p^j)) = avbP p ^ r := by
    have a := afJSum (by norm_num : (0:ℝ) < 1/3) (pow_pos hp.pos r)
    rw [Nat.divisors_prime_pow hp, sum_map,Nat.cast_pow,show (2:ℝ)*(1/3)=2/3 by norm_num,
      ← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity)] at a
    exact a
  have h := eq (k+1)
  rw [sum_range_succ,eq k,pow_succ (avbP p)] at h
  linarith only [h]

/-- The prime step has two cases, according to whether p already divides d. -/
theorem avbJStep (hp : p.Prime) (hd : 0 < d) :
    afJ (1/3) (p*d) = (avbP p - 1) * afJ (1/3) d +
      (if p ∣ d then afJ (1/3) d else 0) := by
  have ha : (0:ℝ) < 1/3 := by norm_num
  by_cases h : p ∣ d
  · rw [ite_eq_left h]
    obtain ⟨k,r,miss,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
    have cp := hp.coprime_iff_not_dvd.mpr miss
    cases k with
    | zero => exact False.elim (miss (by simpa using h))
    | succ k =>
      rw [← mul_assoc, ← pow_succ', avmMul ha (cp.pow_left _), avmMul ha (cp.pow_left _),
        avbJPower hp (k+1), avbJPower hp k,pow_succ]
      ring
  · rw [ite_eq_right h,add_zero,avmMul ha (hp.coprime_iff_not_dvd.mpr h),
      avmJPrime hp ha,show (2:ℝ)*(1/3)=2/3 by norm_num,avbP]

#print axioms avbAProduct
#print axioms avbJStep
end Pairing.Work.Growth
