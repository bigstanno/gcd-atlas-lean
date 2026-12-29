import ARHighNull
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000

private def awuLegTerm (d : ℕ) := afJ (3/8) d / (d:ℝ)

/-- Bound d^(-1/4) by c via a rational fourth-power comparison. -/
private theorem awuLegFourth {d : ℕ} {c : ℝ} (cp : 0 < c) (test : 1 ≤ c^4*(d:ℝ)) :
    (d:ℝ)^(2*(3/8:ℝ)) ≤ c*d := by
  have b : (1:ℝ) ≤ c*(d:ℝ)^(1/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (by positivity : 0 ≤ c*(d:ℝ)^(1/4:ℝ)) (by decide : (4:ℕ) ≠ 0)).mp
    rw [one_pow,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg d),
      show (1:ℝ)/4 * (↑(4:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    exact test
  have h := mul_le_mul_of_nonneg_right b (show 0 ≤ (d:ℝ)^(2*(3/8:ℝ)) by positivity)
  rw [one_mul,mul_assoc,← Real.rpow_add_of_nonneg (Nat.cast_nonneg d)
    (by norm_num) (by norm_num),show (1:ℝ)/4+2*(3/8)=1 by norm_num,Real.rpow_one] at h
  exact h

private theorem awuLegTwo : (2:ℝ)^(2*(3/8:ℝ)) ≤ 841/500 := by
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2:ℝ)^(2*(3/8:ℝ)))
    (by norm_num : (0:ℝ) ≤ 841/500) (by decide : (4:ℕ)≠0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem awuLegJTwo : afJ (3/8) 2 = (2:ℝ)^(2*(3/8:ℝ))-1 := by
  have h := (alJordan (by norm_num : (0:ℝ)<3/8) (by decide : 1 ≤ 2)).2
    (Or.inr Nat.prime_two)
  simpa [alCoef] using h

/-- Use the tangent to x^(3/4) at (750/473)^4. Its slope is 473/1000
and its vertical intercept is strictly below one. -/
private theorem awuLegTangent (d : ℕ) : (d:ℝ)^(2*(3/8:ℝ))-1 ≤ 473/1000*d := by
  let z := (750/473:ℝ)^4
  have zp : 0 < z := by unfold z; norm_num
  have t : z^(3/4:ℝ) = (750/473:ℝ)^3 := by
    unfold z
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 750/473)]
    norm_num
  have h : -1 ≤ (d:ℝ)/z - 1 := by linarith [div_nonneg (Nat.cast_nonneg d) zp.le]
  have b := rpow_one_add_le_one_add_mul_self h (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  rw [show 1+((d:ℝ)/z-1)=(d:ℝ)/z by ring,Real.div_rpow (Nat.cast_nonneg d) zp.le,t] at b
  unfold z at b
  rw [show (2:ℝ)*(3/8)=3/4 by norm_num]
  field_simp at b
  linarith only [b]

/-- For odd d>1 also remove the divisor 2 from the possible contribution of 2d.
No squarefreeness is needed, so this applies to d=p*q even for p=q. -/
private theorem awuLegPair {d : ℕ} {c : ℝ} (hd : 1 < d) (odd : Odd d)
    (cap : (d:ℝ)^(2*(3/8:ℝ))-1 ≤ c*d) : awuLegTerm d + awuLegTerm (2*d) ≤ 1341/1000*c := by
  have ap : (0:ℝ) < 3/8 := by norm_num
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
  have b := sum_le_sum_of_subset_of_nonneg (f:=afJ (3/8)) sub
    (fun e he _ => (afJPos ap (Nat.pos_of_mem_divisors he)).le)
  rw [sum_insert apart,sum_insert two,awuLegJTwo,afJSum ap pos,afJSum ap dp,
    Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at b
  have unit := (alJordan ap pos).1
  rw [alCoef,ite_eq_right hd.ne'] at unit
  have lo := (afJPos ap pos).le.trans unit
  have u : awuLegTerm d ≤ c := (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr (unit.trans cap)
  have v : awuLegTerm (2*d) ≤ 341/1000*c := by
    rw [awuLegTerm,div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [b,cap,mul_le_mul_of_nonneg_right awuLegTwo lo]
  linarith only [u,v]

/-- Repeated entries in a cover can only increase the sum. -/
private theorem awuLegList (l : List ℕ) (s : Finset ℕ) (cover : ∀ d ∈ s, d ∈ l) :
    ∑ d ∈ s, awuLegTerm d ≤ (l.map awuLegTerm).sum := by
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
      _ ≤ awuLegTerm d + ∑ e ∈ s.erase d, awuLegTerm e := by
        by_cases h : d ∈ s
        · exact (add_sum_erase s awuLegTerm h).symm.le
        · rw [erase_eq_of_notMem h]
          apply le_add_of_nonneg_left
          by_cases z : d = 0
          · simp [awuLegTerm,z]
          exact div_nonneg (afJPos (by norm_num : (0:ℝ)<3/8) (Nat.pos_of_ne_zero z)).le
            (Nat.cast_nonneg _)
      _ ≤ _ := add_le_add le_rfl (ih _ sub)

private theorem awuLegHighB {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 500000 ≤ 2*(p*q)) {c e : ℝ}
    (cp : (p:ℝ)^(2*(3/8:ℝ))-1 ≤ c*p)
    (cq : (q:ℝ)^(2*(3/8:ℝ))-1 ≤ e*q) :
    ahB (2*(p*q)) (3/8) ≤ (1341/1000)*(1+c+e+45/1000) := by
  have cover : ∀ e ∈ (2*(p*q)).divisors, e ∈ [1,2,p,2*p,q,2*q,p*q,2*(p*q)] := by
    intro e he
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp he).1
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hy
    rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;> simp
  refine (awuLegList _ _ cover).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have one : awuLegTerm 1 + awuLegTerm 2 ≤ 1341/1000 := by
    have j : afJ (3/8) 1 = 1 := by simpa using afJSum (by norm_num : (0:ℝ)<3/8) (by decide : 0 < 1)
    unfold awuLegTerm
    rw [j,awuLegJTwo,Nat.cast_one,Nat.cast_ofNat]
    linarith only [awuLegTwo]
  have op := hp.odd_of_ne_two (by omega)
  have oq := hq.odd_of_ne_two (by omega)
  have u := awuLegPair hp.one_lt op cp
  have w := awuLegFourth (d:=p*q) (by norm_num : (0:ℝ)<45/1000)
    (by linarith only [show (250000:ℝ) ≤ (↑(p*q:ℕ):ℝ) by
          exact_mod_cast (show 250000 ≤ p*q by omega)])
  have right := awuLegPair hq.one_lt oq cq
  have both := awuLegPair (c:=45/1000) (show 1<p*q by omega) (op.mul oq) (by linarith only [w])
  linarith only [one,u,right,both]

private theorem awuLegQ {q : ℕ} (qg : 1582 ≤ q) :
    (q:ℝ)^(2*(3/8:ℝ))-1 ≤ 159/1000*q := by
  have f := awuLegFourth (d:=q) (by norm_num : (0:ℝ)<159/1000)
    (by linarith only [show (1582:ℝ) ≤ q by exact_mod_cast qg])
  linarith only [f]

/-- When p is small the lower bound on q improves. The split avoids combining
the worst possible p contribution with the worst possible q contribution. -/
theorem awuLegSmall {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 500000 ≤ 2*(p*q)) (qbig : 1582 ≤ q) : ahB (2*(p*q)) (3/8) ≤ 218/100 := by
  rcases le_total 32 p with h|h
  · have f := awuLegFourth (d:=p) (by norm_num : (0:ℝ)<421/1000)
      (by linarith only [show (32:ℝ) ≤ p by exact_mod_cast h])
    exact (awuLegHighB hp hq pg le size (c:=421/1000) (by linarith only [f])
      (awuLegQ qbig)).trans (by norm_num)
  · have qg : 7812 ≤ q := by
      have u := Nat.mul_le_mul_right q h
      omega
    have f := awuLegFourth (d:=q) (by norm_num : (0:ℝ)<107/1000)
      (by linarith only [show (7812:ℝ) ≤ q by exact_mod_cast qg])
    exact (awuLegHighB hp hq pg le size (e:=107/1000) (awuLegTangent p)
      (by linarith only [f])).trans (by norm_num)

theorem awuLegBig {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 500000 ≤ 2*(p*q)) (qbig : 1582 ≤ q) (big : 768 ≤ p) : ahB (2*(p*q)) (3/8) ≤ 187/100 := by
  have f := awuLegFourth (d:=p) (by norm_num : (0:ℝ)<190/1000)
    (by linarith only [show (768:ℝ) ≤ p by exact_mod_cast big])
  exact (awuLegHighB hp hq pg le size (c:=190/1000) (by linarith only [f])
    (awuLegQ qbig)).trans (by norm_num)

#print axioms awuLegSmall
#print axioms awuLegBig
end Pairing.Work.Growth
