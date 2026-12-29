import ARHighNull
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000

private def asfBoundTerm (d : ℕ) := afJ (2/5) d / (d:ℝ)

/-- Bound d^(-1/5) by c via a rational fifth-power comparison. -/
private theorem asfBoundFifth {d : ℕ} {c : ℝ} (cp : 0 < c) (test : 1 ≤ c^5*(d:ℝ)) :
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

private theorem asfBoundTwo : (2:ℝ)^(2*(2/5:ℝ)) ≤ 9/5 := by
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2:ℝ)^(2*(2/5:ℝ)))
    (by norm_num : (0:ℝ) ≤ 9/5) (by decide : (5:ℕ)≠0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem asfBoundJTwo : afJ (2/5) 2 = (2:ℝ)^(2*(2/5:ℝ))-1 := by
  have h := (alJordan (by norm_num : (0:ℝ)<2/5) (by decide : 1 ≤ 2)).2
    (Or.inr Nat.prime_two)
  simpa [alCoef] using h

/-- Use the tangent to x^(4/5) at (16/11)^5. Its slope is 11/20
and its vertical intercept is strictly below one. -/
private theorem asfBoundTangent (d : ℕ) : (d:ℝ)^(2*(2/5:ℝ))-1 ≤ 11/20*d := by
  let z := (16/11:ℝ)^5
  have zp : 0 < z := by unfold z; norm_num
  have t : z^(4/5:ℝ) = (16/11:ℝ)^4 := by
    unfold z
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16/11)]
    norm_num
  have h : -1 ≤ (d:ℝ)/z - 1 := by linarith [div_nonneg (Nat.cast_nonneg d) zp.le]
  have b := rpow_one_add_le_one_add_mul_self h (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
  rw [show 1+((d:ℝ)/z-1)=(d:ℝ)/z by ring,Real.div_rpow (Nat.cast_nonneg d) zp.le,t] at b
  unfold z at b
  rw [show (2:ℝ)*(2/5)=4/5 by norm_num]
  field_simp at b
  linarith only [b]

/-- For odd d>1 also remove the divisor 2 from the possible contribution of 2d.
No squarefreeness is needed, so this applies to d=p*q even for p=q. -/
private theorem asfBoundPair {d : ℕ} {c : ℝ} (hd : 1 < d) (odd : Odd d)
    (cap : (d:ℝ)^(2*(2/5:ℝ))-1 ≤ c*d) : asfBoundTerm d + asfBoundTerm (2*d) ≤ 7/5*c := by
  have ap : (0:ℝ) < 2/5 := by norm_num
  have pos : 0 < d := by omega
  have dp : 0 < 2*d := by omega
  have apart : 2*d ∉ insert 2 d.divisors := by
    intro h
    rcases mem_insert.mp h with eq|mem
    · omega
    · have := Nat.le_of_dvd pos (Nat.mem_divisors.mp mem).1
      omega
  have two : 2 ∉ d.divisors := by
    intro h
    obtain ⟨k,hk⟩ := odd
    obtain ⟨l,hl⟩ := (Nat.mem_divisors.mp h).1
    omega
  have sub : insert (2*d) (insert 2 d.divisors) ⊆ (2*d).divisors := by
    intro e he
    refine Nat.mem_divisors.mpr ⟨?_,dp.ne'⟩
    rcases mem_insert.mp he with rfl|h
    · exact dvd_refl _
    rcases mem_insert.mp h with rfl|div
    · exact dvd_mul_right _ _
    · exact (Nat.mem_divisors.mp div).1.trans (dvd_mul_left _ _)
  have b := sum_le_sum_of_subset_of_nonneg (f:=afJ (2/5)) sub
    (fun e he _ => (afJPos ap (Nat.pos_of_mem_divisors he)).le)
  rw [sum_insert apart,sum_insert two,asfBoundJTwo,afJSum ap pos,afJSum ap dp,
    Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at b
  have unit := (alJordan ap pos).1
  rw [alCoef,ite_eq_right hd.ne'] at unit
  have lo := (afJPos ap pos).le.trans unit
  have u : asfBoundTerm d ≤ c := (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr (unit.trans cap)
  have v : asfBoundTerm (2*d) ≤ 2/5*c := by
    rw [asfBoundTerm,div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [b,cap,mul_le_mul_of_nonneg_right asfBoundTwo lo]
  linarith only [u,v]

/-- Repeated entries in a cover can only increase the sum. -/
private theorem asfBoundList (l : List ℕ) (s : Finset ℕ) (cover : ∀ d ∈ s, d ∈ l) :
    ∑ d ∈ s, asfBoundTerm d ≤ (l.map asfBoundTerm).sum := by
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
      _ ≤ asfBoundTerm d + ∑ e ∈ s.erase d, asfBoundTerm e := by
        by_cases h : d ∈ s
        · exact (add_sum_erase s asfBoundTerm h).symm.le
        · rw [erase_eq_of_notMem h]
          apply le_add_of_nonneg_left
          by_cases z : d = 0
          · simp [asfBoundTerm,z]
          exact div_nonneg (afJPos (by norm_num : (0:ℝ)<2/5) (Nat.pos_of_ne_zero z)).le
            (Nat.cast_nonneg _)
      _ ≤ _ := add_le_add le_rfl (ih _ sub)

private theorem asfBoundHighB {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) {c : ℝ} (cp : (p:ℝ)^(2*(2/5:ℝ))-1 ≤ c*p) : ahB (2*(p*q)) (2/5) ≤ (7/5)*(1+c+215/1000+46/1000) := by
  have qg : 2236 ≤ q := by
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
  refine (asfBoundList _ _ cover).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have one : asfBoundTerm 1 + asfBoundTerm 2 ≤ 7/5 := by
    have j : afJ (2/5) 1 = 1 := by simpa using afJSum (by norm_num : (0:ℝ)<2/5) (by decide : 0 < 1)
    unfold asfBoundTerm
    rw [j,asfBoundJTwo,Nat.cast_one,Nat.cast_ofNat]
    linarith only [asfBoundTwo]
  have op := hp.odd_of_ne_two (by omega)
  have oq := hq.odd_of_ne_two (by omega)
  have u := asfBoundPair hp.one_lt op cp
  have v := asfBoundFifth (d:=q) (by norm_num : (0:ℝ)<215/1000)
    (by linarith only [show (2236:ℝ) ≤ q by exact_mod_cast qg])
  have w := asfBoundFifth (d:=p*q) (by norm_num : (0:ℝ)<46/1000)
    (by linarith only [show (5000000:ℝ) ≤ (↑(p*q:ℕ):ℝ) by
          exact_mod_cast (show 5000000 ≤ p*q by omega)])
  have right := asfBoundPair (c:=215/1000) hq.one_lt oq (by linarith only [v])
  have both := asfBoundPair (c:=46/1000) (show 1<p*q by omega) (op.mul oq) (by linarith only [w])
  linarith only [one,u,right,both]

theorem asfBoundSmall {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) : ahB (2*(p*q)) (2/5) ≤ 254/100 :=
  (asfBoundHighB hp hq pg le size (asfBoundTangent p)).trans (by norm_num)

theorem asfBoundBig {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^7 ≤ 2*(p*q)) (big : 1200 ≤ p) : ahB (2*(p*q)) (2/5) ≤ 211/100 := by
  have f := asfBoundFifth (d:=p) (by norm_num : (0:ℝ)<243/1000)
    (by linarith only [show (1200:ℝ) ≤ p by exact_mod_cast big])
  exact (asfBoundHighB hp hq pg le size (c:=243/1000) (by linarith only [f])).trans (by norm_num)

#print axioms asfBoundSmall
#print axioms asfBoundBig
end Pairing.Work.Growth
