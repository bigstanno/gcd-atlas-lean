import AVBInner
import AUDMixed

noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

def avbOff (q d : ℕ) :=
  ∑ k ∈ acPairs (6*q-1), avbOne q d k.1 * avbOne q d k.2

def avbTerm (q d : ℕ) := afJ (1/3) d * avbOff q d

theorem avbOffEq (q d : ℕ) :
    avbOff q d = avbInner q d ^ 2 - ∑ i ∈ range (6*q-1), avbOne q d i ^ 2 := by
  let f : Fin (6*q-1) → ℝ := fun i => avbOne q d i
  have off (i j : Fin (6*q-1)) : Study03.off (fun i j => f i * f j) i j =
      f i * f j - (if i=j then f i ^ 2 else 0) := by
    by_cases h : i=j <;> simp [Study03.off,h,sq]
  have t : Study03.total (fun i j => f i * f j) = (∑ i, f i)^2 - ∑ i, f i^2 := by
    simp only [Study03.total,off,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
      ← mul_sum,← sum_mul]
    ring
  rw [avbOff, aeSum (fun i j => f i * f j),t]
  unfold f avbInner
  rw [Fin.sum_univ_eq_sum_range (avbOne q d),
    Fin.sum_univ_eq_sum_range (fun i => avbOne q d i ^ 2)]

private theorem avbLeg (hq : q.Prime) (d i : ℕ) (ord : ¬ q ∣ i+1) :
    afSel (1/3) d i * Arrival.kernel (1/3) i (6*q-1) = avbOne q d i := by
  have qp := hq.pos
  have g := Nat.Coprime.gcd_mul_right_cancel_right 6 (hq.coprime_iff_not_dvd.mpr ord)
  have z : (↑(i+1:ℕ):ℝ)^(2/3:ℝ) =
      (↑(i+1:ℕ):ℝ)^(1/3:ℝ) * (↑(i+1:ℕ):ℝ)^(1/3:ℝ) := by
    rw [← Real.rpow_add (by positivity),show (1:ℝ)/3+1/3=2/3 by ring]
  rw [avbOne,ite_eq_right ord,abHit,afSel]
  by_cases hd : d ∣ i+1
  · rw [ite_eq_left hd,ite_eq_left hd,Halves.power,Study03.kernelValue,← Arrival.castSize,
      ← Arrival.castSize,Nat.sub_add_cancel (by omega : 1 ≤ 6*q),g,
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity),
      show (↑(2:ℕ):ℝ)*(1/3:ℝ)=2/3 by norm_num, avbWeight, avbN, z]
    ring
  · rw [ite_eq_right hd,ite_eq_right hd,zero_mul,mul_zero,zero_mul]

private theorem avbPair (hq : q.Prime) (k : Fin (6*q-1) × Fin (6*q-1)) :
    (if ¬ (q ∣ k.1.val+1 ∨ q ∣ k.2.val+1) then aeW (1/3) k * aeV (1/3) k else 0) =
      ∑ d ∈ Icc 1 (6*q-1), afJ (1/3) d * (avbOne q d k.1 * avbOne q d k.2) := by
  split
  · rename_i miss
    rw [afEdge (by norm_num : (0:ℝ) < 1/3),sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [afMaskEq,aeV,← avbLeg hq d _ (not_or.mp miss).1,
      ← avbLeg hq d _ (not_or.mp miss).2]
    ring
  · rename_i hit
    rcases not_not.mp hit with a|b
    · simp [avbOne,a]
    · simp [avbOne,b]

theorem avbTermOutside (hd : d ∉ Icc 1 (6*q-1)) : avbTerm q d = 0 := by
  have z (i : Fin (6*q-1)) : avbOne q d i = 0 := by
    have miss : ¬ d ∣ i.val+1 := fun h => hd (mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h (Nat.succ_pos _),(Nat.le_of_dvd (Nat.succ_pos _) h).trans i.isLt⟩)
    simp [avbOne,abHit,miss]
  unfold avbTerm avbOff
  simp only [z,sum_const_zero,mul_zero]

/-- The actual ordered, distinct ordinary pairs give exactly this series.
At each finite q it is supported on d=1,...,6q−1. -/
theorem avbExpansion (hq : q.Prime) :
    aufOrdinary q (1/3) = ∑' d : ℕ, avbTerm q d := by
  have eq : acPairs (6*q-1) \ aufPairs q =
      (acPairs (6*q-1)).filter (fun k => ¬ (q ∣ k.1.val+1 ∨ q ∣ k.2.val+1)) := by
    ext k
    constructor
    · intro hk
      obtain ⟨h,r⟩ := mem_sdiff.mp hk
      exact mem_filter.mpr ⟨h, fun t => r (mem_filter.mpr ⟨h,t⟩)⟩
    · intro hk
      obtain ⟨h,r⟩ := mem_filter.mp hk
      exact mem_sdiff.mpr ⟨h, fun t => r (mem_filter.mp t).2⟩
  rw [aufOrdinary,eq,sum_filter,tsum_eq_sum (s:=Icc 1 (6*q-1)) (fun _ hd => avbTermOutside hd)]
  simp_rw [avbPair hq]
  rw [sum_comm]
  simp only [avbTerm,avbOff,mul_sum]

#print axioms avbOffEq
#print axioms avbTermOutside
#print axioms avbExpansion
end Pairing.Work.Growth
