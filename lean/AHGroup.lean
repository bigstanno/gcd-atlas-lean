import AFFinal

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000
variable {n : ℕ} {a : ℝ}

/-- The edge weight reconstructed from all positive common divisors of
both old labels and the incoming label n. The Fin indices start at zero. -/
def ahShared (n : ℕ) (a : ℝ) (k : Fin (n-1) × Fin (n-1)) : ℝ :=
  (Nat.gcd (Nat.gcd (k.1.val+1) (k.2.val+1)) n : ℝ) ^ (2*a) /
    ((Arrival.size k.1 * Arrival.size k.2) ^ a)

private theorem ahCommon (k : Fin (n-1) × Fin (n-1)) :
    (Nat.gcd (Nat.gcd (k.1.val+1) (k.2.val+1)) n).divisors =
      ((Icc 1 (n-1)).filter (fun d => d ∣ n)).filter
        (fun d => d ∣ k.1.val+1 ∧ d ∣ k.2.val+1) := by
  have gp := Nat.gcd_pos_of_pos_left n
    (Nat.gcd_pos_of_pos_left (k.2.val+1) (Nat.succ_pos k.1.val))
  ext d
  rw [Nat.mem_divisors,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,mem_filter,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hi,hj⟩,hd⟩,_⟩
    have dp := Nat.pos_of_dvd_of_pos hi (Nat.succ_pos k.1.val)
    have dm := Nat.le_of_dvd (Nat.succ_pos k.1.val) hi
    exact ⟨⟨⟨dp,dm.trans k.1.isLt⟩,hd⟩,hi,hj⟩
  · exact fun h => ⟨⟨h.2,h.1.2⟩,gp.ne'⟩

theorem ahExpand (ha : 0 < a) (k : Fin (n-1) × Fin (n-1)) :
    ahShared n a k =
      ∑ d ∈ (Icc 1 (n-1)).filter (fun d => d ∣ n), afJ a d * afMask a d k := by
  have gp := Nat.gcd_pos_of_pos_left n
    (Nat.gcd_pos_of_pos_left (k.2.val+1) (Nat.succ_pos k.1.val))
  rw [ahShared,← afJSum ha gp,ahCommon,div_eq_mul_inv,sum_mul,sum_filter]
  simp only [afMask,mul_ite,mul_zero]

/-- The sum runs over every proper divisor of n, including 1. The scale
is the number of ordered off-diagonal pairs of old labels. -/
theorem ahGroup (hn : 4 ≤ n) (ha : 0 < a) :
    (∑ d ∈ (Icc 1 (n-1)).filter (fun d => d ∣ n), afPart (n-1) a d) =
      ((acPairs (n-1)).card : ℝ) * aeCov (acPairs (n-1)) (ahShared n a) (aeV a) := by
  have hp : 0 < ((acPairs (n-1)).card : ℝ) := by
    rw [aeCard]
    exact aePop (by omega)
  have eq : (∑ d ∈ (Icc 1 (n-1)).filter (fun d => d ∣ n), afPart (n-1) a d) =
      ∑ k ∈ acPairs (n-1), ahShared n a k * (aeV a k - aeAvg (acPairs (n-1)) (aeV a)) := by
    simp only [afPart,mul_sum,ahExpand ha,sum_mul,mul_assoc]
    exact sum_comm
  rw [eq]
  simp only [aeCov,aeAvg,mul_sub,sum_sub_distrib,← sum_mul]
  field_simp

private theorem ahFull (a : ℝ) {m : ℕ} (k : Fin m × Fin m) :
    aeW a k = (Nat.gcd (k.1.val+1) (k.2.val+1) : ℝ) ^ (2*a) /
      ((Arrival.size k.1 * Arrival.size k.2) ^ a) := by
  have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
  rw [aeW,Halves.power,Study03.kernelValue,Real.div_rpow (by positivity) sp.le,
      ← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat]

/-- The factor left over after grouping depends only on the ratio of the
pair gcd to the gcd of all three labels. -/
theorem ahFactor (a : ℝ) (k : Fin (n-1) × Fin (n-1)) :
    aeW a k = ahShared n a k *
      ((Nat.gcd (k.1.val+1) (k.2.val+1) : ℝ) /
        (Nat.gcd (Nat.gcd (k.1.val+1) (k.2.val+1)) n : ℝ)) ^ (2*a) := by
  have gp := Nat.gcd_pos_of_pos_left n
    (Nat.gcd_pos_of_pos_left (k.2.val+1) (Nat.succ_pos k.1.val))
  have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
  rw [ahFull,ahShared,Real.div_rpow (by positivity) (by positivity)]
  field_simp

theorem ahSharedLe (ha : 0 ≤ a) (k : Fin (n-1) × Fin (n-1)) :
    ahShared n a k ≤ aeW a k := by
  have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
  have gp := Nat.gcd_pos_of_pos_left (k.2.val+1) (Nat.succ_pos k.1.val)
  rw [ahFull,ahShared]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.gcd_le_left n gp))
      (by positivity)) (by positivity)

theorem ahSharedEq (ha : 0 < a) (k : Fin (n-1) × Fin (n-1)) :
    ahShared n a k = aeW a k ↔ Nat.gcd (k.1.val+1) (k.2.val+1) ∣ n := by
  have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
  have gp := Nat.gcd_pos_of_pos_left (k.2.val+1) (Nat.succ_pos k.1.val)
  rw [ahFull,ahShared,div_left_inj₀ (by positivity)]
  constructor
  · intro h
    by_contra hn
    have ne : Nat.gcd (Nat.gcd (k.1.val+1) (k.2.val+1)) n ≠ Nat.gcd (k.1.val+1) (k.2.val+1) :=
      fun eq => hn (eq ▸ Nat.gcd_dvd_right _ _)
    exact (not_lt_of_ge h.ge) (Real.rpow_lt_rpow (by positivity)
      (Nat.cast_lt.mpr (lt_of_le_of_ne (Nat.gcd_le_left n gp) ne)) (by positivity))
  · intro h
    rw [Nat.gcd_eq_left h]

#print axioms ahExpand
#print axioms ahGroup
#print axioms ahFactor
#print axioms ahSharedLe
#print axioms ahSharedEq
end Pairing.Work.Growth
