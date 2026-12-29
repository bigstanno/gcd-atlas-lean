import AFSign
import AFWeight
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2300000
variable {m p q : ℕ} {a : ℝ}

def afSel (a : ℝ) (q i : ℕ) : ℝ :=
  if q ∣ i+1 then ((Arrival.size i)^a)⁻¹ else 0

theorem afMaskEq (a : ℝ) (q : ℕ) (k : Fin m × Fin m) :
    afMask a q k = afSel a q k.1 * afSel a q k.2 := by
  unfold afMask afSel
  rw [Real.mul_rpow (Arrival.sizePos _).le (Arrival.sizePos _).le, mul_inv]
  split_ifs <;> simp_all

theorem afMarginal (w f : Fin m → ℝ) :
    ∑ k ∈ acPairs m, w k.1 * w k.2 * (f k.1 + f k.2) =
      2 * ∑ i, w i * ((∑ j, w j) - w i) * f i := by
  simp only [mul_add,sum_add_distrib]
  have l : (∑ k ∈ acPairs m, w k.1 * w k.2 * f k.1) =
      ∑ i, w i * ((∑ j, w j) - w i) * f i := by
    have eq (i j : Fin m) :
        Study03.off (fun i j => w i * w j * f i) i j =
        w i * w j * f i - (if i=j then w i * w i * f i else 0) := by
      by_cases h : i=j <;> simp [Study03.off,h]
    rw [aeSum (fun i j => w i * w j * f i)]
    simp only [Study03.total,eq,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
      ← sum_mul, ← mul_sum, mul_sub,sub_mul]
  have r : (∑ k ∈ acPairs m, w k.1 * w k.2 * f k.2) =
      ∑ k ∈ acPairs m, w k.1 * w k.2 * f k.1 := by
    rw [aeSum (fun i j => w i * w j * f j),aeSum (fun i j => w i * w j * f i)]
    unfold Study03.total
    rw [sum_comm]
    simp only [Study03.off, @eq_comm (Fin m),mul_comm]
  rw [r,l,two_mul]

def afIndex (q i : ℕ) := i*q+(q-1)

theorem afIndexEq (hq : 0 < q) (i : ℕ) : afIndex q i + 1 = (i+1)*q := by
  unfold afIndex
  rw [add_mul,one_mul]
  omega

theorem afIndexDiv (hq : 0 < q) (i : ℕ) : afIndex q i / q = i := by
  rw [afIndex,mul_comm i q,Nat.mul_add_div hq,Nat.div_eq_of_lt (by omega),add_zero]

theorem afIndexLt (hq : 0 < q) {i : ℕ} :
    afIndex q i < 2*(p*q)-1 ↔ i < 2*p-1 := by
  have e := afIndexEq hq i
  rw [← Nat.mul_assoc]
  have hh : (i+1)*q < 2*p*q ↔ i+1 < 2*p := Nat.mul_lt_mul_right hq
  omega

theorem afReindex (hq : 0 < q) (f : ℕ → ℝ) :
    (∑ i ∈ range (2*p-1), f (afIndex q i)) =
    ∑ j ∈ (range (2*(p*q)-1)).filter (fun j => q ∣ j+1), f j := by
  refine sum_bij (fun i _ => afIndex q i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_filter,mem_range,afIndexLt hq,afIndexEq hq]
    exact ⟨mem_range.mp hi,dvd_mul_left _ _⟩
  · intro i _ j _ e
    exact (afIndexDiv hq i).symm.trans ((congrArg (· / q) e).trans (afIndexDiv hq j))
  · intro j hj
    obtain ⟨h,d⟩ := mem_filter.mp hj
    obtain ⟨r,e⟩ := d
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at e)
    have eq : afIndex q (r-1) = j := by
      apply Nat.succ.inj
      change afIndex q (r-1) + 1 = j + 1
      rw [afIndexEq hq,Nat.sub_add_cancel hr,mul_comm,e]
    exact ⟨r-1,mem_range.mpr ((afIndexLt hq).mp (eq.symm ▸ mem_range.mp h)),eq⟩

end Pairing.Work.Growth
