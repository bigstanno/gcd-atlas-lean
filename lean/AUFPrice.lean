import AUFSquare
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n i j q : ℕ} {a : ℝ}

def aufPrice (q : ℕ) (a : ℝ) (j : ℕ) :=
  (if q ∣ j+1 then (1:ℝ) else 0) + aufRate q a * (Real.sqrt ((j:ℝ)+1))⁻¹

private theorem aufNN (q : ℕ) (a : ℝ) (j : ℕ) : 0 ≤ aufPrice q a j := by
  unfold aufPrice aufRate
  split <;> positivity

private theorem aufBW (hq : q.Prime) (ha : 0 ≤ a)
    (i j : Fin (6*q-1)) (hy : q ∣ i.val+1) :
    Arrival.kernel a i j * (Arrival.kernel a i (6*q-1) * Arrival.kernel a j (6*q-1))
    ≤ aufPrice q a j := by
  have hp := hq.pos
  have l : 6*q-1 < 6*q := by omega
  have p (i j : ℕ) : 0 < Arrival.kernel a i j := by
    rw [Halves.power]
    exact Real.rpow_pos_of_pos (Study03.kn _ _) _
  have u := (aufKernel ha (i.isLt.trans l) l).2
  rw [mul_left_comm]
  apply (mul_le_of_le_one_left (mul_pos (p _ _) (p _ _)).le u).trans
  by_cases h : q ∣ j.val+1
  · rw [aufPrice,ite_eq_left h]
    have b := (aufKernel ha i.isLt j.isLt).2
    have c := (aufKernel ha (j.isLt.trans l) l).2
    exact ((mul_le_of_le_one_left (p _ _).le b).trans c).trans
      (le_add_of_nonneg_right (by unfold aufRate; positivity))
  have x := aufSquare hq (i.isLt.trans l) hy (j.isLt.trans l) h a
  have y := aufSquare hq l (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 6*q)]; exact dvd_mul_left _ _) (j.isLt.trans l) h a
  have sym : Arrival.kernel a (6*q-1) j = Arrival.kernel a j (6*q-1) := by
    rw [Halves.power a,Halves.power a,Study03.kernelValue,Study03.kernelValue,
      Nat.gcd_comm,mul_comm (Arrival.size (6*q-1))]
  rw [sym] at y
  rw [aufPrice,ite_eq_right h,zero_add]
  nlinarith only [x,y,sq_nonneg (Arrival.kernel a i j - Arrival.kernel a j (6*q-1))]

private theorem aufPSum (hq : q.Prime) (a : ℝ) :
    (∑ j : Fin (6*q-1), aufPrice q a j.val) ≤ 5 + 36 * (1 + (↑(6*q:ℕ):ℝ)^(1-4*a)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => aufPrice q a i)]
  unfold aufPrice
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,atLabels q hq.pos,
      ← mul_sum]
  have x := (zRootSum (6*q-1)).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (show (↑(6*q-1:ℕ):ℝ) ≤ (↑(6*q:ℕ):ℝ) by
      exact_mod_cast Nat.sub_le _ _)) (by norm_num))
  push_cast only [Nat.cast_ofNat]
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left x (show 0 ≤ aufRate q a by unfold aufRate; positivity)).trans
  have hp := hq.pos
  unfold aufRate
  have nz : 0 < Real.sqrt (↑(6*q:ℕ):ℝ) := by positivity
  field_simp
  linarith

theorem aufStrongMass (hq : q.Prime) (ha : 0 ≤ a) :
    aufRetained q a ≤ 410 + 360 * (↑(6*q:ℕ):ℝ)^(1-4*a) := by
  let m := 6*q-1
  let S := (univ : Finset (Fin m)).filter (fun i => q ∣ i.val+1)
  have c : S.card = 5 := by
    refine Eq.trans ?_ (atLabels q hq.pos)
    apply card_bij (fun i _ => i.val)
    · exact fun i hi => mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => Fin.ext h
    · intro j hj
      exact ⟨⟨j,mem_range.mp (mem_filter.mp hj).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
  let f (i j : Fin m) := if i ∈ S then aufPrice q a j.val else 0
  have fp (i j : Fin m) : 0 ≤ f i j := by
    unfold f
    split
    · exact aufNN _ _ _
    · exact le_rfl
  have cap (k : Fin m × Fin m) (h : k ∈ aufPairs q) :
      aeW a k * aeV a k ≤ f k.1 k.2 + f k.2 k.1 := by
    rcases (mem_filter.mp h).2 with u|u
    · apply le_add_of_le_of_nonneg _ (fp _ _)
      rw [show f k.1 k.2 = aufPrice q a k.2 by unfold f; rw [ite_eq_left (show k.1 ∈ S from mem_filter.mpr ⟨mem_univ _,u⟩)]]
      exact aufBW hq ha k.1 k.2 u
    · apply le_add_of_nonneg_of_le (fp _ _)
      rw [show f k.2 k.1 = aufPrice q a k.1 by unfold f; rw [ite_eq_left (show k.2 ∈ S from mem_filter.mpr ⟨mem_univ _,u⟩)]]
      have e : Arrival.kernel a k.1 k.2 = Arrival.kernel a k.2 k.1 := by
        rw [Halves.power a,Halves.power a,Study03.kernelValue,Study03.kernelValue,
          Nat.gcd_comm,mul_comm (Arrival.size k.1)]
      rw [aeW,aeV,e,mul_comm (Arrival.kernel a k.1 m)]
      exact aufBW hq ha k.2 k.1 u
  have t : (∑ i : Fin m, ∑ j : Fin m, f i j) ≤
      5 * (5 + 36 * (1 + (↑(6*q:ℕ):ℝ)^(1-4*a))) := by
    rw [sum_comm]
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,c,
      Nat.cast_ofNat,← mul_sum]
    exact mul_le_mul_of_nonneg_left (aufPSum hq a) (by norm_num)
  apply (sum_le_sum cap).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ =>
    add_nonneg (fp k.1 k.2) (fp k.2 k.1))).trans
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,
      sum_comm (f:=fun i j => f j i)]
  linarith only [t]

#print axioms aufStrongMass
end Pairing.Work.Growth
