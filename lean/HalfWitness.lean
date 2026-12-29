import HalfCore
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 3200000
def cell (n : ℕ) (p : Pair) :=
  if p.1=p.2 then 0 else kernel s p.1 p.2 * V (n-1) p.1 * V (n-1) p.2
def unit3 (l : ℕ) := 1 / (2*(l:ℝ))^3

lemma sw (n i j : ℕ) : cell n (j,i) = cell n (i,j) := by
  simp only [cell]
  rw [show kernel s j i = kernel s i j by unfold kernel geom;rw [Nat.gcd_comm,mul_comm (powN j s)]]
  split_ifs <;> first | ring1 | omega

lemma hit {n i j l a b c : ℕ} (hn : 0 < n) (hi : 0 < i) (hj : 0 < j) (ne : i≠j)
    (hl : 0 < l) (a1 : a ∣ i) (a2 : a ∣ j) (b1 : b ∣ i) (b2 : b ∣ n)
    (c1 : c ∣ j) (c2 : c ∣ n) (prod : i*j*n = 2*l*(a*b*c)) :
    unit3 l ≤ cell n (i-1,j-1) := by
  have h := Study03.hit hn hi hj ne hl a1 a2 b1 b2 c1 c2 prod
  simp only [Study03.cell,show i-1 ≠ j-1 by omega,ite_false,Study03.V,Study03.unit3] at h
  simp only [cell,show i-1 ≠ j-1 by omega,ite_false,V,unit3]
  apply le_of_sq_le_sq
  · simp only [mul_pow,sqK]
    have t := pow_le_pow_left₀ (by positivity) h 3
    rw [div_pow,one_pow,pow_right_comm] at t
    rw [div_pow,one_pow]
    convert t using 1 <;> ring
  · exact (mul_pos (mul_pos (kp _ _) (kp _ _)) (kp _ _)).le

lemma collect (n : ℕ) (s : Finset Pair)
    (sub : ∀ p ∈ s, p.1 < n-1 ∧ p.2 < n-1) :
    ∑ p ∈ s, cell n p ≤ observed (n-1) := by
  rw [observed_eq,Study03.pairs,← Finset.sum_product']
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) ?_
  · simpa using sub p hp
  · intro p _ _
    unfold cell V
    split
    · exact le_rfl
    · exact (mul_pos (mul_pos (kp _ _) (kp _ _)) (kp _ _)).le

lemma twoCells (n i j l : ℕ) (hi : i<n-1) (hj : j<n-1) (ne : i≠j)
    (a : unit3 l ≤ cell n (i,j)) : 2*unit3 l ≤ observed (n-1) := by
  have h := collect n {(i,j),(j,i)} (by simp [hi,hj])
  rw [Finset.sum_insert (by simp [ne]),Finset.sum_singleton,sw n i j] at h
  linarith

lemma sixCells (n i j k l : ℕ) (hi : i<n-1) (hj : j<n-1) (hk : k<n-1)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (a : unit3 l ≤ cell n (i,j))
    (b : unit3 l ≤ cell n (i,k)) (c : unit3 l ≤ cell n (j,k)) :
    6*unit3 l ≤ observed (n-1) := by
  have h := collect n {(i,j),(j,i),(i,k),(k,i),(j,k),(k,j)} (by simp [hi,hj,hk])
  simp [ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk] at h
  rw [sw n i j,sw n i k,sw n j k] at h
  linarith

lemma oddCells {l t : ℕ} (hl : 3≤l) (ht : 0 < t) :
    2*unit3 l ≤ observed (t*l-1) := by
  have lt : 2*t<t*l := by nlinarith
  refine twoCells (t*l) (t-1) (2*t-1) l (by omega) (by omega) (by omega) ?_
  exact hit (a:=t) (b:=t) (c:=t) (by omega) ht (by omega) (by omega)
    (by omega) dvd_rfl (dvd_mul_left _ _) dvd_rfl (dvd_mul_right _ _)
    (dvd_mul_left _ _) (dvd_mul_right _ _) (by ring)

lemma fourCells {t : ℕ} (ht : 0 < t) : 2*unit3 2 ≤ observed (4*t-1) := by
  refine twoCells (4*t) (t-1) (2*t-1) 2 (by omega) (by omega) (by omega) ?_
  exact hit (a:=t) (b:=t) (c:=2*t) (by omega) ht (by omega) (by omega)
    (by omega) dvd_rfl (dvd_mul_left _ _) dvd_rfl (dvd_mul_left _ _) dvd_rfl
    ⟨2,by ring⟩ (by ring)

lemma evenCells {l t : ℕ} (hl : 3≤l) (ht : 0 < t) :
    6*unit3 l ≤ observed (2*(t*l)-1) := by
  have lt : 2*t<t*l := by nlinarith
  have d : 2*t ∣ 2*(t*l) := ⟨l,by ring⟩
  have e : t ∣ 2*(t*l) := ⟨2*l,by ring⟩
  refine sixCells (2*(t*l)) (t-1) (2*t-1) (t*l-1) l (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · exact hit (a:=t) (b:=t) (c:=2*t) (by omega) ht (by omega) (by omega)
      (by omega) dvd_rfl (dvd_mul_left _ _) dvd_rfl e dvd_rfl d (by ring)
  · exact hit (a:=t) (b:=t) (c:=t*l) (by omega) ht (by omega) (by omega)
      (by omega) dvd_rfl (dvd_mul_right _ _) dvd_rfl e dvd_rfl (dvd_mul_left _ _) (by ring)
  · exact hit (a:=t) (b:=2*t) (c:=t*l) (by omega) (by omega) (by omega) (by omega)
      (by omega) (dvd_mul_left _ _) (dvd_mul_right _ _) dvd_rfl d dvd_rfl (dvd_mul_left _ _) (by ring)
#print axioms evenCells
end Halves



