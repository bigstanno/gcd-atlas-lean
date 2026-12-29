import ARMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000

private def asBTerm (d : ℕ) := afJ (1/8) d / (d:ℝ)

private theorem asBTwo : (2:ℝ)^(2*(1/8:ℝ)) ≤ 6/5 := by
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2:ℝ)^(2*(1/8:ℝ)))
    (by norm_num : (0:ℝ) ≤ 6/5) (by decide : (4:ℕ)≠0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem asBJTwo : afJ (1/8) 2 = (2:ℝ)^(2*(1/8:ℝ))-1 := by
  have h := (alJordan (by norm_num : (0:ℝ)<1/8) (by decide : 1 ≤ 2)).2
    (Or.inr Nat.prime_two)
  simpa [alCoef] using h

/-- Use the tangent to x^(1/4) at (4/3)^4. Its slope is 27/256
and its vertical intercept is one. -/
private theorem asBTangent (d : ℕ) : (d:ℝ)^(2*(1/8:ℝ))-1 ≤ 27/256*d := by
  let z := (4/3:ℝ)^4
  have zp : 0 < z := by unfold z; norm_num
  have t : z^(1/4:ℝ) = (4/3:ℝ)^1 := by
    unfold z
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4/3)]
    norm_num
  have h : -1 ≤ (d:ℝ)/z - 1 := by linarith [div_nonneg (Nat.cast_nonneg d) zp.le]
  have b := rpow_one_add_le_one_add_mul_self h (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  rw [show 1+((d:ℝ)/z-1)=(d:ℝ)/z by ring,Real.div_rpow (Nat.cast_nonneg d) zp.le,t] at b
  unfold z at b
  rw [show (2:ℝ)*(1/8)=1/4 by norm_num]
  field_simp at b
  linarith only [b]

/-- For odd d>1 also remove the divisor 2 from the possible contribution of 2d.
No squarefreeness is needed, so this applies to d=p*q even for p=q. -/
private theorem asBPair {d : ℕ} {c : ℝ} (hd : 1 < d) (odd : Odd d)
    (cap : (d:ℝ)^(2*(1/8:ℝ))-1 ≤ c*d) : asBTerm d + asBTerm (2*d) ≤ 11/10*c := by
  have ap : (0:ℝ) < 1/8 := by norm_num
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
  have b := sum_le_sum_of_subset_of_nonneg (f:=afJ (1/8)) sub
    (fun e he _ => (afJPos ap (Nat.pos_of_mem_divisors he)).le)
  rw [sum_insert apart,sum_insert two,asBJTwo,afJSum ap pos,afJSum ap dp,
    Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at b
  have unit := (alJordan ap pos).1
  rw [alCoef,ite_eq_right hd.ne'] at unit
  have lo := (afJPos ap pos).le.trans unit
  have u : asBTerm d ≤ c := (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr (unit.trans cap)
  have v : asBTerm (2*d) ≤ 1/10*c := by
    rw [asBTerm,div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [b,cap,mul_le_mul_of_nonneg_right asBTwo lo]
  linarith only [u,v]

/-- Repeated entries in a cover can only increase the sum. -/
private theorem asBList (l : List ℕ) (s : Finset ℕ) (cover : ∀ d ∈ s, d ∈ l) :
    ∑ d ∈ s, asBTerm d ≤ (l.map asBTerm).sum := by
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
      _ ≤ asBTerm d + ∑ e ∈ s.erase d, asBTerm e := by
        by_cases h : d ∈ s
        · exact (add_sum_erase s asBTerm h).symm.le
        · rw [erase_eq_of_notMem h]
          apply le_add_of_nonneg_left
          by_cases z : d = 0
          · simp [asBTerm,z]
          exact div_nonneg (afJPos (by norm_num : (0:ℝ)<1/8) (Nat.pos_of_ne_zero z)).le
            (Nat.cast_nonneg _)
      _ ≤ _ := add_le_add le_rfl (ih _ sub)

private theorem asBCover {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (c : ℝ) (cap : ∀ d : ℕ, q ≤ d → (d:ℝ)^(2*(1/8:ℝ))-1 ≤ c*d) :
    ahB (2*(p*q)) (1/8) ≤ (11/10)*(1+27/256+2*c) := by
  have cover : ∀ e ∈ (2*(p*q)).divisors, e ∈ [1,2,p,2*p,q,2*q,p*q,2*(p*q)] := by
    intro e he
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp he).1
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hy
    rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;> simp
  refine (asBList _ _ cover).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have one : asBTerm 1 + asBTerm 2 ≤ 11/10 := by
    have j : afJ (1/8) 1 = 1 := by simpa using afJSum (by norm_num : (0:ℝ)<1/8) (by decide : 0 < 1)
    unfold asBTerm
    rw [j,asBJTwo,Nat.cast_one,Nat.cast_ofNat]
    linarith only [asBTwo]
  have op := hp.odd_of_ne_two (by omega)
  have oq := hq.odd_of_ne_two (by omega)
  have u := asBPair hp.one_lt op (asBTangent p)
  have right := asBPair hq.one_lt oq (cap q le_rfl)
  have both := asBPair (show 1<p*q by nlinarith) (op.mul oq) (cap _ (Nat.le_mul_of_pos_left _ hp.pos))
  linarith only [one,u,right,both]

theorem asBAll {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    ahB (2*(p*q)) (1/8) ≤ 29/20 :=
  (asBCover hp hq pg le (27/256) (fun d _ => asBTangent d)).trans (by norm_num)

theorem asBLarge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 256 ≤ q) : ahB (2*(p*q)) (1/8) ≤ 63/50 := by
  refine (asBCover hp hq pg le (1/64) ?_).trans (by norm_num)
  intro d h
  have gd : (256:ℝ) ≤ d := by exact_mod_cast big.trans h
  have pd : (0:ℝ) < d := by linarith
  have pow : (64:ℝ) ≤ (d:ℝ)^(3/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 64)
      (by positivity : 0 ≤ (d:ℝ)^(3/4:ℝ)) (by decide : (4:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast pd.le,show (3/4:ℝ)*(↑(4:ℕ):ℝ)=3 by norm_num,
        Real.rpow_ofNat]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) gd 3)
  have mul := mul_le_mul_of_nonneg_right pow (show 0 ≤ (d:ℝ)^(2*(1/8:ℝ)) by positivity)
  rw [← Real.rpow_add pd,show (3/4:ℝ)+2*(1/8)=1 by norm_num,Real.rpow_one] at mul
  linarith

#print axioms asBAll
#print axioms asBLarge
end Pairing.Work.Growth
