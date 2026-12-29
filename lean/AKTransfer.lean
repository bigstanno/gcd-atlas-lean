import AKAlone
import AJMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2000000
variable {n q : ℕ} {K : Finset ℕ} {a : ℝ}

def akWeight {m : ℕ} (K : Finset ℕ) (a : ℝ) (k : Fin m × Fin m) : ℝ :=
  ∑ d ∈ K, afJ a d * afMask a d k

theorem akMono {m : ℕ} (ha : 0 < a) (ks : K ⊆ Icc 1 m) {S : Finset ℕ} (sub : S ⊆ K)
    (k : Fin m × Fin m) : akWeight S a k ≤ akWeight K a k := by
  apply sum_le_sum_of_subset_of_nonneg sub
  intro d hd _
  apply mul_nonneg (afJPos ha (mem_Icc.mp (ks hd)).1).le
  have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
  unfold afMask
  split <;> positivity

theorem akCommon {m : ℕ} (ha : 0 < a) (ks : K ⊆ Icc 1 m)
    (pq : q.Prime) (one : 1 ∈ K) (inc : q ∈ K)
    (k : Fin m × Fin m) (u : q ∣ k.1.val+1) (v : q ∣ k.2.val+1) :
    (q:ℝ)^(2*a) / (Arrival.size k.1 * Arrival.size k.2)^a ≤ akWeight K a k := by
  have sub : q.divisors ⊆ K := by
    rw [Nat.Prime.divisors pq]
    exact insert_subset one (singleton_subset_iff.mpr inc)
  refine le_trans (le_of_eq ?_) (akMono ha ks sub k)
  rw [← afJSum ha pq.pos,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro d hd
  have dv := (Nat.mem_divisors.mp hd).1
  simp only [afMask,dv.trans u,dv.trans v,and_self,ite_true]

theorem akTransfer (ha : 0 < a) (sub : K ⊆ Icc 1 (n-1))
    (h : let s := acPairs (n-1)
         2 * (∑ k ∈ s, aeW a k) * aeAvg s (aeV a) <
           (∑ k ∈ s, akWeight K a k * aeV a k)) :
    ahDom n a K := by
  let s := acPairs (n-1)
  let μ := aeAvg s (aeV a)
  have vp (k : Fin (n-1) × Fin (n-1)) : 0 ≤ aeV a k := by
    unfold aeV
    rw [Halves.power a, Halves.power a]
    exact mul_nonneg (Real.rpow_nonneg (Study03.kn _ _).le _) (Real.rpow_nonneg (Study03.kn _ _).le _)
  have mp : 0 ≤ μ := div_nonneg (sum_nonneg fun k _ => vp k) (Nat.cast_nonneg _)
  have b (k : Fin (n-1) × Fin (n-1)) : akWeight K a k ≤ aeW a k := by
    rw [afEdge ha]
    exact akMono ha (Subset.refl _) sub k
  have upper := mul_le_mul_of_nonneg_right (sum_le_sum (s:=s) (fun k _ => b k)) mp
  have eq : ahNet n a K =
      (∑ k ∈ s, akWeight K a k * aeV a k) - (∑ k ∈ s, akWeight K a k)*μ := by
    rw [sum_mul,← sum_sub_distrib]
    simp only [← mul_sub]
    unfold μ s
    simp only [ahNet,afPart,akWeight,sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  change 2*(∑ k ∈ s, aeW a k)*μ < (∑ k ∈ s, akWeight K a k * aeV a k) at h
  rw [ahDom,eq]
  refine lt_of_le_of_lt (akLossBound n ha) ?_
  change (∑ k ∈ s, aeW a k)*μ < _
  linarith only [h,upper]

#print axioms akTransfer
end Pairing.Work.Growth
