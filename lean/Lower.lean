import Limits
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def samples : List P := [⟨(1,0), by unfold prim; decide⟩,
  ⟨(2,0), by unfold prim; decide⟩,
  ⟨(2,1), by unfold prim; decide⟩,
  ⟨(3,0), by unfold prim; decide⟩,
  ⟨(3,2), by unfold prim; decide⟩,
  ⟨(4,0), by unfold prim; decide⟩,
  ⟨(4,1), by unfold prim; decide⟩,
  ⟨(4,2), by unfold prim; decide⟩,
  ⟨(4,3), by unfold prim; decide⟩,
  ⟨(5,0), by unfold prim; decide⟩,
  ⟨(5,4), by unfold prim; decide⟩,
  ⟨(6,0), by unfold prim; decide⟩,
  ⟨(6,1), by unfold prim; decide⟩,
  ⟨(6,2), by unfold prim; decide⟩,
  ⟨(6,3), by unfold prim; decide⟩,
  ⟨(6,4), by unfold prim; decide⟩,
  ⟨(6,5), by unfold prim; decide⟩,
  ⟨(7,0), by unfold prim; decide⟩,
  ⟨(7,2), by unfold prim; decide⟩,
  ⟨(7,4), by unfold prim; decide⟩,
  ⟨(7,6), by unfold prim; decide⟩,
  ⟨(8,0), by unfold prim; decide⟩,
  ⟨(8,1), by unfold prim; decide⟩,
  ⟨(8,3), by unfold prim; decide⟩,
  ⟨(8,4), by unfold prim; decide⟩,
  ⟨(8,6), by unfold prim; decide⟩,
  ⟨(8,7), by unfold prim; decide⟩,
  ⟨(9,0), by unfold prim; decide⟩,
  ⟨(9,2), by unfold prim; decide⟩,
  ⟨(9,6), by unfold prim; decide⟩,
  ⟨(9,8), by unfold prim; decide⟩]
def sample := samples.toFinset
def fee (p : P) : ℝ := 2 * (if p.val.2 < p.val.1 then
    (size p.val.2)⁻¹ * ((size p.val.1)^2)⁻¹ else 0)
lemma fee_eq (p : P) : fee p = 2 * tri 1 p.val := by
  unfold fee tri
  rw [inverse, show (-(1:ℝ)-1) = -2 by norm_num,
    Real.rpow_neg (by positivity : (0:ℝ) ≤ (p.val.1:ℝ)+1),Real.rpow_two]
  rfl
lemma fee_nn (p : P) : 0 ≤ fee p := by
  unfold fee size
  split <;> positivity
set_option maxHeartbeats 10000000 in
lemma sample_total : ∑ p ∈ sample, fee p = 53/36 := by
  rw [sample,List.sum_toFinset fee (by decide : samples.Nodup)]
  norm_num [samples,fee,size,List.sum_cons]
lemma sample_small : ∀ p ∈ sample, p.val.1 < 10 := by
  simp [sample,samples]

lemma mean_lower (m : ℕ) (hm : 1023 ≤ m) :
    53/36 * (1-10/(m:ℝ)) ≤ edges 1 m / (m:ℝ) := by
  have h := grouped 1 m
  rw [← h.tsum_eq, ← sample_total, Finset.sum_mul]
  refine le_trans ?_ (h.summable.sum_le_tsum sample ?_)
  · refine Finset.sum_le_sum fun p hp => ?_
    unfold piece
    rw [← fee_eq]
    apply mul_le_mul_of_nonneg_left _ (fee_nn p)
    have le := sample_small p hp
    have posm : (0:ℝ)<m := by positivity
    have hl := Nat.lt_mul_div_succ m (Nat.succ_pos p.val.1)
    have hcast := (Nat.cast_lt (α:=ℝ)).mpr hl
    push_cast at hcast
    simp only [Nat.succ_eq_add_one] at hcast
    have hsize : (p.val.1:ℝ) ≤ 9 := by exact_mod_cast (show p.val.1 ≤ 9 by omega)
    unfold share size
    field_simp
    nlinarith
  · intro p _
    unfold piece
    rw [← fee_eq]
    exact mul_nonneg (fee_nn p) (shareBound _ _).1

lemma Hstep (n : ℕ) : harmonic 1 (n+1) = harmonic 1 n + (size n)⁻¹ := by
  unfold harmonic
  rw [Finset.sum_range_succ]
  exact congrArg (_ + ·) (inverse n)

lemma Hmono : Monotone (harmonic 1) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Hstep]
  exact le_add_of_nonneg_right (inv_nonneg.mpr (sizePos n).le)

lemma deltaMono : Monotone (fun n => harmonic 1 (2*n) - harmonic 1 n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [show 2*(n+1)=2*n+1+1 by omega,Hstep (2*n+1),Hstep (2*n), Hstep n]
  unfold size
  push_cast
  field_simp
  nlinarith

lemma Hbig (k : ℕ) : 27/10 + k*(13/20:ℝ) ≤ harmonic 1 (8*2^k) := by
  have a : (27:ℝ)/10 ≤ harmonic 1 8 := by norm_num [harmonic,Finset.sum_range_succ,Real.rpow_neg]
  have b : (13:ℝ)/20 ≤ harmonic 1 (2*8) - harmonic 1 8 := by
    norm_num [harmonic,Finset.sum_range_succ,Real.rpow_neg]
  induction k with
  | zero => simpa using a
  | succ k ih =>
    have h := deltaMono (show 8 ≤ 8*2^k from Nat.le_mul_of_pos_right _ (by positivity))
    dsimp only at h
    rw [show 8*2^(k+1)=2*(8*2^k) by ring]
    push_cast
    linarith
#print axioms mean_lower
#print axioms Hbig
end Study03





