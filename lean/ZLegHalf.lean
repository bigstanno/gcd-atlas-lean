import ZEdgeRoot

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 3200000

/-- A new prime factor at most doubles the divisor count, even on repetition. -/
private theorem zDoubleDiv {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (p*n).divisors.card ≤ 2*n.divisors.card := by
  have sub : (p*n).divisors ⊆ n.divisors ∪ n.divisors.image (p*·) := by
    intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    by_cases hit : p ∣ d
    · obtain ⟨k,rfl⟩ := hit
      exact mem_union_right _ (mem_image.mpr
        ⟨k,Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp dv,hn.ne'⟩,rfl⟩)
    · have cop := (hp.coprime_iff_not_dvd.mpr hit).symm
      exact mem_union_left _ (Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_left dv,hn.ne'⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add_left card_image_le _

private theorem zHalfTerm {n d i j m : ℕ} (hn : 0 < n) (hd : 0 < d)
    (g : Nat.gcd (i+1) n = d) (hi : i+1 = d*(j+1)) (hm : n = d*m) :
    Arrival.kernel (1/2) i (n-1) = (Real.sqrt ((j:ℝ)+1))⁻¹ / Real.sqrt m := by
  rw [Halves.power,← Real.sqrt_eq_rpow,Study03.kernelValue,← Arrival.castSize,
    ← Arrival.castSize,Nat.sub_add_cancel hn,g,hi,hm]
  push_cast
  have eq : (d:ℝ)^2 / (d*((j:ℝ)+1)*(d*(m:ℝ))) = 1 / (((j:ℝ)+1)*(m:ℝ)) := by
    rw [show (d:ℝ)*((j:ℝ)+1)*(d*(m:ℝ)) = (d:ℝ)^2*(((j:ℝ)+1)*m) by ring]
    rw [← div_div,div_self (by positivity : (d:ℝ)^2 ≠ 0)]
  rw [eq,Real.sqrt_div (by positivity),Real.sqrt_one,Real.sqrt_mul (by positivity),
    one_div,mul_inv,div_eq_mul_inv]

/-- In the gcd-d class write i+1=d*(j+1) and n=d*m. Dropping coprimality
only increases the resulting sum of reciprocal square roots. -/
private theorem zHalfClass {n d : ℕ} (hn : 0 < n) (hd : d ∈ n.divisors) :
    (∑ i ∈ (range (n-1)).filter (fun i => Nat.gcd (i+1) n = d),
      Arrival.kernel (1/2) i (n-1)) ≤ 2 := by
  have dp := Nat.pos_of_mem_divisors hd
  obtain ⟨m,hm⟩ := (Nat.mem_divisors.mp hd).1
  have mp : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn : 0 < d*m)
  let S := (range (n-1)).filter (fun i => Nat.gcd (i+1) n = d)
  let f (i : ℕ) := (i+1)/d-1
  have iden (i : ℕ) (hi : i ∈ S) : i+1 = d*(f i+1) := by
    have dv : d ∣ i+1 := (mem_filter.mp hi).2 ▸ Nat.gcd_dvd_left (i+1) n
    have le := Nat.le_of_dvd (Nat.succ_pos i) dv
    have up := (Nat.le_div_iff_mul_le dp).mpr (by simpa using le : 1*d ≤ i+1)
    unfold f
    rw [Nat.sub_add_cancel up,Nat.mul_div_cancel' dv]
  have inj : Set.InjOn f S := by
    intro i hi j hj e
    have a := iden i hi
    rw [e,← iden j hj] at a
    omega
  have sub : S.image f ⊆ range m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have le := mem_range.mp (mem_filter.mp hi).1
    have w : d*(f i+1) ≤ d*m := by rw [← iden i hi,← hm]; omega
    exact mem_range.mpr (Nat.le_of_mul_le_mul_left w dp)
  refine le_trans (sum_le_sum_of_injOn (g := fun j : ℕ => (Real.sqrt ((j:ℝ)+1))⁻¹ / Real.sqrt m)
    f inj sub (fun i hi => (zHalfTerm hn dp (mem_filter.mp hi).2 (iden i hi) hm).le)
    (fun j _ _ => by positivity)) ?_
  rw [← sum_div,div_le_iff₀ (by positivity : 0 < Real.sqrt m)]
  exact zRootSum m

/-- The total incoming weight at exponent 1/2 is at most two
per divisor, including the unused gcd class n. -/
theorem zLegDiv {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin (n-1), Arrival.kernel (1/2) i (n-1) ≤ 2*(n.divisors.card:ℝ) := by
  have h (i : ℕ) (_ : i ∈ range (n-1)) : Nat.gcd (i+1) n ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => Arrival.kernel (1/2) i (n-1)),
    ← sum_fiberwise_of_maps_to h (fun i => Arrival.kernel (1/2) i (n-1))]
  refine (sum_le_sum (fun d hd => zHalfClass hn hd)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem zLegHalf {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∑ i : Fin (2*(p*q)-1), Arrival.kernel (1/2) i (2*(p*q)-1) ≤ 16 := by
  have n := Nat.mul_pos hp.pos hq.pos
  have a := zDoubleDiv Nat.prime_two n
  have b := zDoubleDiv hp hq.pos
  have c : q.divisors.card ≤ 2 := by
    simpa using zDoubleDiv hq (show 0 < 1 by decide)
  refine (zLegDiv (Nat.mul_pos (by decide) n)).trans ?_
  exact_mod_cast (show 2 * (2*(p*q)).divisors.card ≤ 16 by omega)

#print axioms zLegDiv
#print axioms zLegHalf
end Pairing.Work.Growth
