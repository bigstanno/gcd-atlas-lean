import AtlasLaw
noncomputable section
namespace Pairing.Board
set_option maxHeartbeats 2000000
open Finset
lemma exceptPeak {n : ℕ} (v : Fin n → ℝ) (nv : ∀ i, 0 ≤ v i) (h : Fin n) :
    let z := total (fun i j => v i*v j)
    let y := (∑ i,v i) - v h
    0 ≤ z - 2*v h*y ∧ z - 2*v h*y ≤ y^2 ∧ 0 ≤ y := by
  let s := univ.erase h
  let w := fun i j => off (fun i j => v i*v j) i j
  have hv : (∑ i,v i) - v h = ∑ i ∈ s, v i :=
    sub_eq_of_eq_add (sum_erase_add _ _ (mem_univ h)).symm
  have hz : total (fun i j => v i*v j) - 2*v h*((∑ i,v i)-v h) =
      ∑ i ∈ s, ∑ j ∈ s, w i j := by
    rw [hv]
    change (∑ i, ∑ j, w i j) - _ = _
    rw [← sum_erase_add _ (fun i => ∑ j, w i j) (mem_univ h)]
    have sep (i : Fin n) : (∑ j, w i j) = (∑ j ∈ s, w i j) + w i h :=
      (sum_erase_add _ _ (mem_univ h)).symm
    simp_rw [sep]
    rw [sum_add_distrib]
    have r : (∑ i ∈ s, w i h) = (∑ i ∈ s, v i)*v h := by
      rw [sum_mul];exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    have c : (∑ i ∈ s, w h i) = v h*(∑ i ∈ s, v i) := by
      rw [mul_sum];exact sum_congr rfl fun i hi => ite_eq_right (Ne.symm (mem_erase.mp hi).1)
    change (∑ i ∈ s, ∑ j ∈ s,w i j) + (∑ i ∈ s,w i h) + _ - _ = _
    rw [r,c,show w h h=0 by simp [w,off]]
    ring
  dsimp only
  rw [hz,hv,pow_two,sum_mul]
  refine ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => ?_,sum_le_sum fun i _ => ?_,
    sum_nonneg fun i _ => nv i⟩
  · simp only [w,off];split;exact le_rfl;exact mul_nonneg (nv _) (nv _)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  simp only [w,off];split;exact mul_nonneg (nv _) (nv _);exact le_rfl

theorem offPeakBound {p q : ℕ} (hp : 1≤p) (hq : 1≤q) (a : ℝ) :
    0 ≤ cross p q a ∧ cross p q a ≤ mass p q a ^ 2 ∧ 0 ≤ mass p q a := by
  have pq : 0<p*q := Nat.mul_pos hp hq
  let h : Fin (m p q) := ⟨p*q-1,by unfold m;omega⟩
  have e : h.val+1=p*q := by dsimp [h];omega
  have peak : b p q a h = (p:ℝ)^a := by
    rw [b,kernel,e,Nat.gcd_eq_left (dvd_mul_left _ _)]
    push_cast
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have n (i : Fin (m p q)) : 0 ≤ b p q a i := by unfold b kernel;positivity
  have g := exceptPeak _ n h
  rw [peak] at g
  exact g
#print axioms offPeakBound
end Pairing.Board
