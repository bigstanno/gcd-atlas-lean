import ALRise
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

def alF (n i : ℕ) : ℝ := (n:ℝ)/(↑(i+1:ℕ):ℝ)
def alG (n i : ℕ) : ℝ := alF n i * (Nat.gcd (i+1) n : ℝ)^2
def alA (n : ℕ) (k : Fin (n-1) × Fin (n-1)) := alF n k.1 * alF n k.2
def alB (n : ℕ) (k : Fin (n-1) × Fin (n-1)) := alG n k.1 * alG n k.2
def alMask {m : ℕ} (d : ℕ) (k : Fin m × Fin m) : ℝ :=
  if d ∣ k.1.val+1 ∧ d ∣ k.2.val+1 then 1 else 0

def alX (n d : ℕ) (a : ℝ) := ahQ n (ahX n d a)
def alY (n : ℕ) (a : ℝ) := ahQ n (ahL n 1 a a)
def alZ (n d : ℕ) (a : ℝ) := ahQ n (ahL n d a (2*a))

theorem alFone {i : ℕ} (hi : i < n-1) : 1 ≤ alF n i := by
  rw [alF,one_le_div (by positivity)]
  exact_mod_cast (show i+1 ≤ n by omega)

theorem alGone {i : ℕ} (hi : i < n-1) : 1 ≤ alG n i := by
  have p := Nat.gcd_pos_of_pos_left n (Nat.succ_pos i)
  exact one_le_mul_of_one_le_of_one_le (alFone hi)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ Nat.gcd (i+1) n from p)))

theorem alAone (k : Fin (n-1) × Fin (n-1)) : 1 ≤ alA n k :=
  one_le_mul_of_one_le_of_one_le (alFone k.1.isLt) (alFone k.2.isLt)
theorem alBone (k : Fin (n-1) × Fin (n-1)) : 1 ≤ alB n k :=
  one_le_mul_of_one_le_of_one_le (alGone k.1.isLt) (alGone k.2.isLt)

theorem alLines (n d i : ℕ) (a : ℝ) :
    ahX n d a i = (if d ∣ i+1 then (alF n i)^a else 0) ∧
    ahL n 1 a a i = (alG n i)^a ∧
    ahL n d a (2*a) i = (if d ∣ i+1 then (alF n i * alG n i)^a else 0) := by
  have f : 0 ≤ alF n i := by unfold alF; positivity
  have pow : ahPower n a i = (alF n i)^a := by simp [ahPower,alF]
  have pow2 : ahPower n (2*a) i = ((alF n i)^2)^a := by
    rw [← Real.rpow_natCast_mul f,Nat.cast_ofNat]
    simp [ahPower,alF]
  simp only [ahX,ahL,one_dvd,ite_true,pow,pow2,alG,← mul_assoc,← sq,
    Real.mul_rpow f (sq_nonneg _),Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _),Nat.cast_ofNat,and_self]

theorem alXs (n d : ℕ) (a : ℝ) :
    alX n d a = ∑ k ∈ acPairs (n-1), alMask d k * (alA n k)^a := by
  rw [alX,ahQFin]
  refine sum_congr rfl fun k _ => ?_
  rw [(alLines n d _ a).1,(alLines n d _ a).1,alA,Real.mul_rpow
    (zero_le_one.trans (alFone k.1.isLt)) (zero_le_one.trans (alFone k.2.isLt)),alMask]
  by_cases x : d ∣ k.1.val+1 <;> by_cases y : d ∣ k.2.val+1 <;> simp [x,y]

theorem alYs (n : ℕ) (a : ℝ) :
    alY n a = ∑ k ∈ acPairs (n-1), (alB n k)^a := by
  rw [alY,ahQFin]
  refine sum_congr rfl fun k _ => ?_
  rw [(alLines n 1 _ a).2.1,(alLines n 1 _ a).2.1,alB,Real.mul_rpow
    (zero_le_one.trans (alGone k.1.isLt)) (zero_le_one.trans (alGone k.2.isLt))]

theorem alZs (n d : ℕ) (a : ℝ) :
    alZ n d a = ∑ k ∈ acPairs (n-1), alMask d k * (alA n k)^a * (alB n k)^a := by
  rw [alZ,ahQFin]
  refine sum_congr rfl fun k _ => ?_
  rw [(alLines n d _ a).2.2,(alLines n d _ a).2.2,alA,alB,alMask]
  have f (i : Fin (n-1)) := zero_le_one.trans (alFone i.isLt)
  have g (i : Fin (n-1)) := zero_le_one.trans (alGone i.isLt)
  rw [Real.mul_rpow (f _) (g _),Real.mul_rpow (f _) (g _),Real.mul_rpow (f _) (f _),
    Real.mul_rpow (g _) (g _)]
  by_cases x : d ∣ k.1.val+1 <;> by_cases y : d ∣ k.2.val+1 <;> simp [x,y]
  ring

#print axioms alZs
end Pairing.Work.Growth
