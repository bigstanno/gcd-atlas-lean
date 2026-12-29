import ZSix

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 3200000

/-- Keep the diagonal zero even at exponent zero. -/
private def zeCell (a : ℝ) (n : ℕ) (p : ℕ × ℕ) :=
  if p.1 = p.2 then (0:ℝ) else (Study03.cell n p)^a

private theorem zeCollect (a : ℝ) (n : ℕ) (s : Finset (ℕ × ℕ))
    (sub : ∀ p ∈ s, p.1 < n-1 ∧ p.2 < n-1) :
    ∑ p ∈ s, zeCell a n p ≤ nShuffle a (n-1) 1 := by
  have eq : nShuffle a (n-1) 1 =
      Study03.pairs (n-1) (fun i j => (Study03.cell n (i,j))^a) := by
    rw [← Study03.bridge]
    unfold nShuffle Study03.shuffled Study03.total
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [Study03.off,h]
    have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp only [Study03.off,Equiv.Perm.one_apply,ite_eq_right h,Study03.cell,ite_eq_right ne,
      Study03.V,Halves.power a]
    rw [Real.mul_rpow (mul_pos (Study03.kn _ _) (Study03.kn _ _)).le (Study03.kn _ _).le,
      Real.mul_rpow (Study03.kn _ _).le (Study03.kn _ _).le,mul_assoc]
  rw [eq,Study03.pairs,← sum_product']
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) ?_
  · simpa using sub p hp
  · intro p _ _
    unfold zeCell
    split
    · exact le_rfl
    · apply Real.rpow_nonneg
      unfold Study03.cell Study03.V
      split
      · exact le_rfl
      · exact (mul_pos (mul_pos (Study03.kn _ _) (Study03.kn _ _)) (Study03.kn _ _)).le

private theorem zEightCells (a : ℝ) (ha : 0 ≤ a) (n i j k r l : ℕ)
    (hi : i<n-1) (hj : j<n-1) (hk : k<n-1) (hr : r<n-1)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (ir : i≠r) (jr : j≠r) (kr : k≠r)
    (u : Study03.unit3 l ≤ Study03.cell n (i,j)) (v : Study03.unit3 l ≤ Study03.cell n (i,k))
    (w : Study03.unit3 l ≤ Study03.cell n (j,k)) (z : Study03.unit3 l ≤ Study03.cell n (j,r)) :
    8*(Study03.unit3 l)^a ≤ nShuffle a (n-1) 1 := by
  have h := zeCollect a n {(i,j),(j,i),(i,k),(k,i),(j,k),(k,j),(j,r),(r,j)}
    (by simp [hi,hj,hk,hr])
  simp [ij,ik,jk,ir,jr,kr,Ne.symm ij,Ne.symm ik,Ne.symm jk,
    Ne.symm jr,zeCell] at h
  rw [Study03.sw n i j,Study03.sw n i k,Study03.sw n j k,Study03.sw n j r] at h
  have nn : 0 ≤ Study03.unit3 l := by unfold Study03.unit3; positivity
  linarith only [h,Real.rpow_le_rpow nn u ha,Real.rpow_le_rpow nn v ha,
    Real.rpow_le_rpow nn w ha,Real.rpow_le_rpow nn z ha]

/-- In addition to the six ordered off-diagonal pairs on q, 2q, pq,
use the pair 2q, 4q and its transpose. The extra vertex is distinct
precisely because p differs from 4. -/
theorem zEight {p q : ℕ} (pg : 3 ≤ p) (qg : 0 < q) (ne : p ≠ 4) (a : ℝ) (ha : 0 ≤ a) :
    8 ≤ nShuffle a (2*(p*q)-1) 1 / (Study03.unit3 p)^a := by
  have pp : 0 < p := by omega
  rw [le_div_iff₀ (show 0 < (Study03.unit3 p)^a by unfold Study03.unit3; positivity),Nat.mul_comm p q]
  let l := p
  let t := q
  have hl : 3 ≤ l := pg
  have ht : 0 < t := qg
  change 8*(Study03.unit3 l)^a ≤ nShuffle a (2*(t*l)-1) 1
  have lt : 2*t<t*l := by nlinarith
  have d : 2*t ∣ 2*(t*l) := ⟨l,by ring⟩
  have e : t ∣ 2*(t*l) := ⟨2*l,by ring⟩
  have diff : t*l ≠ 4*t := by
    rw [Nat.mul_comm 4 t]
    exact fun eq => ne (Nat.eq_of_mul_eq_mul_left ht eq)
  refine zEightCells a ha (2*(t*l)) (t-1) (2*t-1) (t*l-1) (4*t-1) l
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · exact Study03.hit (a:=t) (b:=t) (c:=2*t) (by omega) ht (by omega) (by omega)
      (by omega) dvd_rfl (dvd_mul_left _ _) dvd_rfl e dvd_rfl d (by ring)
  · exact Study03.hit (a:=t) (b:=t) (c:=t*l) (by omega) ht (by omega) (by omega)
      (by omega) dvd_rfl (dvd_mul_right _ _) dvd_rfl e dvd_rfl (dvd_mul_left _ _) (by ring)
  · exact Study03.hit (a:=t) (b:=2*t) (c:=t*l) (by omega) (by omega) (by omega) (by omega)
      (by omega) (dvd_mul_left _ _) (dvd_mul_right _ _) dvd_rfl d dvd_rfl (dvd_mul_left _ _) (by ring)
  · have twice : 2*t ∣ 4*t := ⟨2,by ring⟩
    exact Study03.hit (a:=2*t) (b:=2*t) (c:=2*t) (by omega) (by omega) (by omega) (by omega)
      (by omega) dvd_rfl twice dvd_rfl d twice d (by ring)

#print axioms zEight
end Pairing.Work.Growth
