import ANExact
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1800000
variable {p q d : ℕ} {a : ℝ}

private theorem anRateUnit (ap : 0 < a) (hd : 0 < d) : anRate d a ≤ 1 := by
  rw [anRate, div_le_one (by positivity)]
  exact ahJLe hd ap

/-- The divisors of d and the singleton 2d are disjoint inside the divisors of 2d. -/
private theorem anRateDouble (ap : 0 < a) (hi : a ≤ 3/8) (hd : 0 < d) :
    anRate (2*d) a ≤ 5/12 := by
  have dp : 0 < 2*d := by omega
  have apart : 2*d ∉ d.divisors := by
    intro h
    have := Nat.le_of_dvd hd (Nat.mem_divisors.mp h).1
    omega
  have sub : insert (2*d) d.divisors ⊆ (2*d).divisors := by
    intro e he
    refine Nat.mem_divisors.mpr ⟨?_,dp.ne'⟩
    rcases mem_insert.mp he with rfl|h
    · exact dvd_refl _
    · exact (Nat.mem_divisors.mp h).1.trans (dvd_mul_left _ _)
  have b := sum_le_sum_of_subset_of_nonneg (f:=afJ a) sub
    (fun e he _ => (afJPos ap (Nat.pos_of_mem_divisors he)).le)
  rw [sum_insert apart,afJSum ap hd,afJSum ap dp] at b
  have bound : (2:ℝ)^(2*a) ≤ 12/7 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2*a ≤ 3/4 by linarith)).trans ?_
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2:ℝ)^(3/4:ℝ))
      (by norm_num : (0:ℝ) ≤ 12/7) (by decide : (4:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [anRate,div_le_iff₀ (by positivity)]
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at b ⊢
  linarith only [b,mul_le_mul_of_nonneg_right bound (show 0 ≤ (d:ℝ)^(2*a) by positivity)]

/-- Duplicates in a covering list increase the bound, including when p=q. -/
private theorem anRateCover (ap : 0 < a) (l : List ℕ) (s : Finset ℕ)
    (cover : ∀ d ∈ s, d ∈ l) :
    ∑ d ∈ s, anRate d a ≤ (l.map (fun d => anRate d a)).sum := by
  induction l generalizing s with
  | nil =>
    have e : s = ∅ := Finset.eq_empty_of_forall_notMem fun d h =>
      List.not_mem_nil (cover d h)
    simp [e]
  | cons d l ih =>
    have sub : ∀ e ∈ s.erase d, e ∈ l := by
      intro e he
      obtain ⟨ne,mem⟩ := mem_erase.mp he
      exact (List.mem_cons.mp (cover e mem)).resolve_left ne
    rw [List.map_cons,List.sum_cons]
    calc
      _ ≤ anRate d a + ∑ e ∈ s.erase d, anRate e a := by
        by_cases h : d ∈ s
        · exact (add_sum_erase s (fun e => anRate e a) h).symm.le
        · rw [erase_eq_of_notMem h]
          apply le_add_of_nonneg_left
          by_cases z : d = 0
          · simp [anRate,z,Real.zero_rpow (by positivity : 2*a ≠ 0)]
          exact div_nonneg (afJPos ap (Nat.pos_of_ne_zero z)).le (by positivity)
      _ ≤ _ := add_le_add le_rfl (ih _ sub)

theorem anRateSum (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (lo : 1/4 ≤ a) (hi : a ≤ 3/8) :
    (∑ e ∈ (2*(p*q)).divisors, anRate e a) ≤ 17/3 := by
  have ap : 0 < a := by linarith
  have cover : ∀ e ∈ (2*(p*q)).divisors, e ∈ [1,2,p,2*p,q,2*q,p*q,2*(p*q)] := by
    intro e he
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp he).1
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hy
    rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;> simp
  refine (anRateCover ap _ _ cover).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  have pq := Nat.mul_pos pp qp
  have two := anRateDouble ap hi (by decide : 0 < 1)
  rw [mul_one] at two
  linarith only [anRateUnit ap (by decide : 0 < 1),two,
    anRateUnit ap pp,anRateDouble ap hi pp,anRateUnit ap qp,anRateDouble ap hi qp,
    anRateUnit ap pq,anRateDouble ap hi pq]

-- Retain the same hypotheses as anRateSum for use on the common exponent interval.
set_option linter.unusedVariables false in
theorem anBase (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (lo : 1/4 ≤ a) (hi : a ≤ 3/8) : 6/5 ≤ ahB (2*(p*q)) a := by
  have ap : 0 < a := by linarith
  have np := Nat.mul_pos Nat.prime_two.pos (Nat.mul_pos hp.pos hq.pos)
  have sub : (2:ℕ).divisors ⊆ (2*(p*q)).divisors := by
    intro e he
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1.trans (dvd_mul_right _ _),np.ne'⟩
  have b := sum_le_sum_of_subset_of_nonneg (f:=fun e => afJ a e / (e:ℝ)) sub
    (fun e he _ => div_nonneg (afJPos ap (Nat.pos_of_mem_divisors he)).le (Nat.cast_nonneg _))
  have one : afJ a 1 = 1 := by simpa using afJSum ap (by decide : 0 < 1)
  have t := afJSum ap Nat.prime_two.pos
  rw [Nat.Prime.divisors Nat.prime_two,sum_insert (by decide),sum_singleton,one] at b t
  have lower : 7/5 ≤ (2:ℝ)^(2*a) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1/2 ≤ 2*a by linarith))
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  refine le_trans ?_ b
  push_cast at t ⊢
  linarith only [t,lower]

#print axioms anRateSum
#print axioms anBase
end Pairing.Work.Growth
