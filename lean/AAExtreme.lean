import ZCutTable

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

/-- A shuffled cell before taking powers. Old vertex labels start at one. -/
def aaAtom {m : ℕ} (i j k l : Fin m) : ℝ :=
  Arrival.kernel 1 i j * (Arrival.kernel 1 k m * Arrival.kernel 1 l m)

private theorem aaOldMinimum {m i j a b : ℕ} (hi : i+1 = m) (hj : j+2 = m)
    (ha : a < m) (hb : b < a) (ne : a ≠ i ∨ b ≠ j) :
    Arrival.kernel 1 i j < Arrival.kernel 1 a b := by
  have cop : (i+1).Coprime (j+1) := by
    rw [show i+1 = (j+1)+1 by omega,Nat.coprime_self_add_left]
    simp
  have smaller : (a+1)*(b+1) < (i+1)*(j+1) := by
    rcases ne with h|h
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : a+1 < i+1)
        (by omega : 0 < b+1)) (Nat.mul_le_mul_left _ (by omega))
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right (b+1) (by omega : a+1 ≤ i+1))
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have ge : 1 ≤ ((Nat.gcd (a+1) (b+1)):ℝ)^2 :=
    one_le_pow₀ (by exact_mod_cast Nat.gcd_pos_of_pos_left (b+1) (Nat.succ_pos a))
  rw [Study03.kernelValue,Study03.kernelValue,cop.gcd_eq_one,Nat.cast_one,one_pow]
  unfold Arrival.size
  exact lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast smaller))
    (div_le_div_of_nonneg_right ge (by positivity))

/-- For n = 2t, the label t-2 is coprime to n. Its leg is strictly
smaller than the leg at n-2 even though the label is smaller. -/
private theorem aaNewLeg {m j w t : ℕ} (big : 9 ≤ t) (odd : Odd t)
    (hm : m+1 = 2*t) (hj : j+2 = m) (hw : w+3 = t) :
    Arrival.kernel 1 w m < Arrival.kernel 1 j m := by
  have wo : Odd (w+1) := by
    obtain ⟨r,hr⟩ := odd
    exact ⟨r-1,by omega⟩
  have c : (w+1).Coprime t := by
    rw [show t = (w+1)+2 by omega,Nat.coprime_self_add_right]
    exact wo.coprime_two_right
  have co : (w+1).Coprime (m+1) := by rw [hm]; exact wo.coprime_two_right.mul_right c
  have gd : 2 ∣ Nat.gcd (j+1) (m+1) :=
    Nat.dvd_gcd ⟨t-1,by omega⟩ ⟨t,hm⟩
  have lower : (2:ℝ) ≤ Nat.gcd (j+1) (m+1) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos j)) gd
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) lower 2
  rw [Study03.kernelValue,Study03.kernelValue,co.gcd_eq_one,Nat.cast_one,one_pow]
  unfold Arrival.size
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right sq (by positivity))
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  norm_num
  exact_mod_cast (show j+1 < 4*(w+1) by omega)

private theorem aaReverse {m : ℕ} (a b : Fin m) :
    aaAtom a b a b = aaAtom b a b a := by
  unfold aaAtom
  rw [Study03.kernelValue,Study03.kernelValue (b:ℕ) (a:ℕ),Nat.gcd_comm,
    mul_comm (Arrival.size a),mul_comm (Arrival.kernel 1 a m)]

/-- Independent choices of an old edge and a pair of incoming legs
produce a cell strictly smaller than every matched cell. The argument
only requires pq to be odd and at least nine, and permits p = q. -/
theorem aaExtreme {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    ∃ i j k l : Fin m, i ≠ j ∧ k ≠ l ∧
      ∀ a b : Fin m, a ≠ b → aaAtom i j k l < aaAtom a b a b := by
  let t := p*q
  let m := 2*t-1
  have big : 9 ≤ t := Nat.mul_le_mul pg (pg.trans le)
  have odd : Odd t := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  have hm : m+1 = 2*t := by unfold m; omega
  let i : Fin m := ⟨m-1,by omega⟩
  let j : Fin m := ⟨m-2,by omega⟩
  let w : Fin m := ⟨t-3,by omega⟩
  have hi : (i:ℕ)+1 = m := by change m-1+1=m; omega
  have hj : (j:ℕ)+2 = m := by change m-2+2=m; omega
  have hw : (w:ℕ)+3 = t := by change t-3+3=t; omega
  have ij : i ≠ j := by omega
  have iw : i ≠ w := by omega
  let S := (univ : Finset (Fin m × Fin m)).filter (fun z => z.1 ≠ z.2)
  let F (z : Fin m × Fin m) := Arrival.kernel 1 z.1 m * Arrival.kernel 1 z.2 m
  have mem (a b : Fin m) (ne : a ≠ b) : (a,b) ∈ S := mem_filter.mpr ⟨mem_univ _,ne⟩
  obtain ⟨⟨k,l⟩,kl,least⟩ := S.exists_min_image F ⟨(i,j),mem i j ij⟩
  have pos : 0 < F (k,l) := mul_pos (Study03.kn _ _) (Study03.kn _ _)
  have ordered (a b : Fin m) (ba : b < a) : aaAtom i j k l < aaAtom a b a b := by
    change Arrival.kernel 1 i j * F (k,l) < Arrival.kernel 1 a b * F (a,b)
    by_cases e : a = i ∧ b = j
    · obtain ⟨rfl,rfl⟩ := e
      apply mul_lt_mul_of_pos_left _ (Study03.kn _ _)
      apply lt_of_le_of_lt (least (i,w) (mem i w iw))
      exact mul_lt_mul_of_pos_left (aaNewLeg big odd hm hj hw) (Study03.kn _ _)
    · have gap : (a:ℕ) ≠ i ∨ (b:ℕ) ≠ j := by omega
      have edge := aaOldMinimum hi hj a.isLt (show (b:ℕ) < a from ba) gap
      exact (mul_lt_mul_of_pos_right edge pos).trans_le
        (mul_le_mul_of_nonneg_left (least _ (mem a b ba.ne')) (Study03.kn _ _).le)
  refine ⟨i,j,k,l,ij,(mem_filter.mp kl).2,?_⟩
  intro a b ab
  rcases lt_or_gt_of_ne ab with lt|gt
  · rw [aaReverse a b]
    exact ordered b a lt
  · exact ordered a b gt

#print axioms aaExtreme
end Pairing.Work.Growth
