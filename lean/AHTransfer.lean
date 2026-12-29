import AHCriteria

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000
variable {n : ℕ} {a : ℝ}

/-- Repeated prime factors can collapse labels in this list, never increase its size. -/
theorem ahCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (2*(p*q)).divisors.card ≤ 8 := by
  let ds := [1,2,p,2*p,q,2*q,p*q,2*(p*q)]
  have sub : (2*(p*q)).divisors ⊆ ds.toFinset := by
    intro d hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hy
    rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;> simp [ds]
  exact (card_le_card sub).trans (List.toFinset_card_le ds)

private theorem ahIncNonneg {m : ℕ} (a : ℝ) (k : Fin m × Fin m) :
    0 ≤ aeV a k := by
  rw [aeV, Halves.power a, Halves.power a]
  exact mul_nonneg (Real.rpow_nonneg (Study03.kn k.1 m).le _)
    (Real.rpow_nonneg (Study03.kn k.2 m).le _)

private theorem ahMaskNonneg {m : ℕ} (a : ℝ) (d : ℕ) (k : Fin m × Fin m) :
    0 ≤ afMask a d k := by
  have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
  unfold afMask
  split <;> positivity

/-- Even if every term in a group is adverse, it costs at most the null mass. -/
private theorem ahLossBound (n : ℕ) (ha : 0 < a) :
    ahLoss n a ≤
      (∑ k ∈ acPairs (n-1), aeW a k) * aeAvg (acPairs (n-1)) (aeV a) := by
  let s := acPairs (n-1)
  let μ := aeAvg s (aeV a)
  have mp : 0 ≤ μ := div_nonneg (sum_nonneg fun k _ => ahIncNonneg a k) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ d ∈ Icc 1 (n-1), afJ a d * ∑ k ∈ s, afMask a d k * μ := by
      refine sum_le_sum fun d hd => ?_
      have jp := (afJPos ha (mem_Icc.mp hd).1).le
      apply max_le
      · rw [afPart, ← mul_neg, ← sum_neg_distrib]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) jp
        rw [← mul_neg, neg_sub]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (ahIncNonneg a k)) (ahMaskNonneg a d k)
      · exact mul_nonneg jp (sum_nonneg fun k _ => mul_nonneg (ahMaskNonneg a d k) mp)
    _ = _ := by
      unfold s μ
      simp only [afEdge ha, sum_mul, mul_sum, mul_assoc]
      exact sum_comm

/-- Transfer a lower bound on the shared weighted sum to dominance over the
sum of all negative Jordan groups, including any losses within the group. -/
theorem ahTransfer {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a)
    (h : let s := acPairs (n-1)
         2 * (∑ k ∈ s, aeW a k) * aeAvg s (aeV a) <
           (∑ k ∈ s, ahShared n a k * aeV a k)) :
    ahDom n a (ahInside n) := by
  let s := acPairs (n-1)
  let μ := aeAvg s (aeV a)
  have mp : 0 ≤ μ := div_nonneg (sum_nonneg fun k _ => ahIncNonneg a k) (Nat.cast_nonneg _)
  have shared : (∑ k ∈ s, ahShared n a k)*μ ≤ (∑ k ∈ s, aeW a k)*μ :=
    mul_le_mul_of_nonneg_right (sum_le_sum fun k _ => ahSharedLe ha.le k) mp
  have eq : ahNet n a (ahInside n) =
      (∑ k ∈ s, ahShared n a k * aeV a k) - (∑ k ∈ s, ahShared n a k)*μ := by
    have count : 0 < (s.card : ℝ) := by
      unfold s
      rw [aeCard]
      exact aePop (by omega)
    rw [ahNet, ahInside, ahGroup hn ha]
    change (s.card:ℝ) * (aeAvg s (fun k => ahShared n a k * aeV a k) -
      aeAvg s (ahShared n a) * μ) = _
    rw [aeAvg,aeAvg]
    field_simp
  change 2*(∑ k ∈ s, aeW a k)*μ < (∑ k ∈ s, ahShared n a k * aeV a k) at h
  rw [ahDom,eq]
  refine lt_of_le_of_lt (ahLossBound n ha) ?_
  change (∑ k ∈ s, aeW a k)*μ < _
  linarith only [h,shared]

#print axioms ahCount
#print axioms ahTransfer
end Pairing.Work.Growth
