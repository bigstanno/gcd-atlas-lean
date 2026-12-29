import Core03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

open Equiv
variable {m : ℕ}
def off (f : Fin m → Fin m → ℝ) (i j : Fin m) := if i=j then 0 else f i j
def total (f : Fin m → Fin m → ℝ) := ∑ i, ∑ j, off f i j
lemma reindex (f : Fin m → Fin m → ℝ) (p : Perm (Fin m)) :
    (∑ i, ∑ j, off f (p i) (p j)) = total f := by
  simp only [Equiv.sum_comp p (off f _)]
  exact Equiv.sum_comp p (fun i => ∑ j, off f i j)
lemma flat (f : Fin m → Fin m → ℝ) {i j a b : Fin m} (h : i≠j) (k : a≠b) :
    (∑ p : Perm (Fin m), off f (p i) (p j)) = ∑ p : Perm (Fin m), off f (p a) (p b) := by
  let q := (swap i a).trans (swap (swap i a j) b)
  have d : a ≠ swap i a j := by simpa using (swap i a).injective.ne h
  have qi : q i = a := by simp [q,swap_apply_of_ne_of_ne d k]
  have qj : q j = b := by simp [q]
  exact (show _ from by
    simpa only [Perm.mul_apply,qi,qj,Equiv.coe_mulRight] using
      (Equiv.sum_comp (Equiv.mulRight (show Perm (Fin m) from q)) (fun p => off f (p i) (p j))).symm)
lemma bridge (f : ℕ → ℕ → ℝ) : total (m:=m) (fun i j => f i j) = pairs m f := by
  unfold total off pairs
  simp only [← Fin.val_inj]
  simp only [← Fin.sum_univ_eq_sum_range]

def shuffled (w f : Fin m → Fin m → ℝ) (p : Perm (Fin m)) :=
  ∑ i, ∑ j, off w i j * off f (p i) (p j)
lemma factor (w f : Fin m → Fin m → ℝ) {a b : Fin m} (k : a≠b) :
    (∑ p, shuffled w f p) = total w * ∑ p : Perm (Fin m), off f (p a) (p b) := by
  unfold shuffled total
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  by_cases h : i=j
  · simp [h,off]
  · rw [flat f h k]
lemma constantTotal : total (m:=m) (fun _ _ => 1) = (m:ℝ)*(m-1) := by
  have e (i j : Fin m) : off (fun _ _ => 1) i j = 1 - (if i=j then 1 else 0) := by
    unfold off;split <;> simp
  simp [total,e,Finset.sum_sub_distrib]
  ring
lemma uniform (hm : 2 ≤ m) (w f : Fin m → Fin m → ℝ) :
    (∑ p, shuffled w f p) / Fintype.card (Perm (Fin m)) =
      total w / m * (total f / ((m:ℝ)-1)) := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have k : a ≠ b := by simp [a,b]
  have t (p : Perm (Fin m)) : shuffled (fun _ _ => 1) f p = total f := by
    rw [← reindex f p]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i=j <;> simp [off,h]
  have l := factor (fun _ _ => 1) f k
  simp only [constantTotal,t,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at l
  rw [factor w f k]
  have c : (0:ℝ) < Fintype.card (Perm (Fin m)) := by positivity
  have d : (2:ℝ) ≤ m := by exact_mod_cast hm
  have e : (0:ℝ)<m-1 := by linarith
  field_simp
  nlinarith only [congrArg (total w * ·) l]
def shuffleQ (m : ℕ) := shuffled (m:=m) (fun i j => kernel 1 i j) (fun i j => V m i * V m j)
theorem averageQ (hm : 2 ≤ m) :
    (∑ p, shuffleQ m p) / Fintype.card (Perm (Fin m)) = expected m := by
  unfold shuffleQ expected
  rw [uniform hm,edges_eq,cross_eq,← bridge,← bridge]
theorem identityQ (m : ℕ) : shuffleQ m 1 = observed m := by
  rw [observed_eq,← bridge]
  unfold shuffleQ shuffled total
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i=j <;> simp [off,h,mul_assoc]
#print axioms averageQ
end Study03
