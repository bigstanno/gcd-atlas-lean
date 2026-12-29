import ANMiddle
import ANSize
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000

private def aoTerm (d : ℕ) := afJ (2/5) d / (d:ℝ)

/-- Bound d^(-1/5) by c via a rational fifth-power comparison. -/
private theorem aoFifth {d : ℕ} {c : ℝ} (cp : 0 < c) (test : 1 ≤ c^5*(d:ℝ)) :
    (d:ℝ)^(2*(2/5:ℝ)) ≤ c*d := by
  have b : (1:ℝ) ≤ c*(d:ℝ)^(1/5:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (by positivity : 0 ≤ c*(d:ℝ)^(1/5:ℝ)) (by decide : (5:ℕ) ≠ 0)).mp
    rw [one_pow,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg d),
      show (1:ℝ)/5 * (↑(5:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    exact test
  have h := mul_le_mul_of_nonneg_right b (show 0 ≤ (d:ℝ)^(2*(2/5:ℝ)) by positivity)
  rw [one_mul,mul_assoc,← Real.rpow_add_of_nonneg (Nat.cast_nonneg d)
    (by norm_num) (by norm_num),show (1:ℝ)/5+2*(2/5)=1 by norm_num,Real.rpow_one] at h
  exact h

/-- The divisors of d already account for d^(4/5) among the divisors of 2d.
Thus the terms for d and 2d are at most c and 2c/5 respectively. -/
private theorem aoPair {d : ℕ} {c : ℝ} (hd : 0 < d) (cp : 0 < c)
    (test : 1 ≤ c^5*(d:ℝ)) : aoTerm d + aoTerm (2*d) ≤ 7/5*c := by
  have ap : (0:ℝ) < 2/5 := by norm_num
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
  have b := sum_le_sum_of_subset_of_nonneg (f:=afJ (2/5)) sub
    (fun e he _ => (afJPos ap (Nat.pos_of_mem_divisors he)).le)
  rw [sum_insert apart,afJSum ap hd,afJSum ap dp,Nat.cast_mul,Nat.cast_ofNat,
    Real.mul_rpow (by norm_num) (by positivity)] at b
  have two : (2:ℝ)^(2*(2/5:ℝ)) ≤ 9/5 := by
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2:ℝ)^(2*(2/5:ℝ)))
      (by norm_num : (0:ℝ) ≤ 9/5) (by decide : (5:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have u := aoFifth cp test
  have odd : aoTerm d ≤ c := (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr
    ((ahJLe hd ap).trans u)
  have even : aoTerm (2*d) ≤ 2/5*c := by
    rw [aoTerm,div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [b,u,mul_le_mul_of_nonneg_right two (show 0 ≤ (d:ℝ)^(2*(2/5:ℝ)) by positivity)]
  linarith only [odd,even]

/-- Repeated entries in a cover can only increase the sum. -/
private theorem aoList (l : List ℕ) (s : Finset ℕ) (cover : ∀ d ∈ s, d ∈ l) :
    ∑ d ∈ s, aoTerm d ≤ (l.map aoTerm).sum := by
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
      _ ≤ aoTerm d + ∑ e ∈ s.erase d, aoTerm e := by
        by_cases h : d ∈ s
        · exact (add_sum_erase s aoTerm h).symm.le
        · rw [erase_eq_of_notMem h]
          apply le_add_of_nonneg_left
          by_cases z : d = 0
          · simp [aoTerm,z]
          exact div_nonneg (afJPos (by norm_num : (0:ℝ)<2/5) (Nat.pos_of_ne_zero z)).le
            (Nat.cast_nonneg _)
      _ ≤ _ := add_le_add le_rfl (ih _ sub)

theorem aoHighB {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^10 ≤ 2*(p*q)) : ahB (2*(p*q)) (2/5) ≤ 3 := by
  have qg : 9^5 ≤ q := by
    by_contra! h
    have u := Nat.mul_le_mul (le.trans h.le) h.le
    omega
  have cover : ∀ e ∈ (2*(p*q)).divisors, e ∈ [1,2,p,2*p,q,2*q,p*q,2*(p*q)] := by
    intro e he
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp he).1
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hy
    rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;> simp
  refine (aoList _ _ cover).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have one := aoPair (by decide : 0 < 1) (by norm_num : (0:ℝ)<1) (by norm_num)
  rw [mul_one] at one
  have left := aoPair hp.pos (by norm_num : (0:ℝ)<5/6)
    (by linarith only [show (3:ℝ) ≤ p by exact_mod_cast pg])
  have right := aoPair hq.pos (by norm_num : (0:ℝ)<1/9)
    (by linarith only [show (9:ℝ)^5 ≤ q by exact_mod_cast qg])
  have both := aoPair (Nat.mul_pos hp.pos hq.pos) (by norm_num : (0:ℝ)<5/54)
    (by linarith only [show (3:ℝ)*9^5 ≤ (↑(p*q:ℕ):ℝ) by exact_mod_cast Nat.mul_le_mul pg qg])
  linarith only [one,left,right,both]

theorem aoHalfB {n : ℕ} (hn : 4 ≤ n) (card : n.divisors.card ≤ 8) :
    ahB n (1/2) ≤ 8 := by
  have each (d : ℕ) (h : d ∈ n.divisors) : afJ (1/2) d / (d:ℝ) ≤ 1 := by
    have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h).1 (show 0 < n by omega)
    have b := ahJLe dp (by norm_num : (0:ℝ)<1/2)
    rw [show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one] at b
    exact (div_le_one (by positivity)).mpr b
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card

#print axioms aoHighB
#print axioms aoHalfB
end Pairing.Work.Growth
