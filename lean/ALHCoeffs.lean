import AKMain

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1300000

private def alhTerm (d : ℕ) : ℝ := afJ (3/8) d / (d:ℝ)

private theorem alhRatio {d : ℕ} (hd : 1 ≤ d) :
    alhTerm d ≤ 1 / (d:ℝ)^(1/4:ℝ) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [alhTerm, div_le_div_iff₀ dp (by positivity)]
  refine (mul_le_mul_of_nonneg_right (ahJLe hd (by norm_num : (0:ℝ)<3/8))
    (by positivity : 0 ≤ (d:ℝ)^(1/4:ℝ))).trans_eq ?_
  rw [← Real.rpow_add dp, show (2:ℝ)*(3/8)+1/4 = 1 by norm_num, Real.rpow_one, one_mul]

/-- The fourth-root tangent gives a summable bound with explicit endpoints. -/
private theorem alhStep {x : ℝ} (hx : 0 < x) :
    (1/(x+1)^(1/4:ℝ))/(x+1) ≤ 4 * (1/x^(1/4:ℝ) - 1/(x+1)^(1/4:ℝ)) := by
  have xp : 0 < x+1 := by positivity
  have h : -1 ≤ -(1 / (x+1)) := by
    have t : (1:ℝ)/(x+1) ≤ 1 := (div_le_one xp).mpr (by linarith)
    linarith only [t]
  have y := rpow_one_add_le_one_add_mul_self h (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)
  rw [show 1+ -(1/(x+1)) = x/(x+1) by field_simp; ring, Real.div_rpow hx.le xp.le] at y
  have z := Real.rpow_le_rpow hx.le (show x ≤ x+1 by linarith) (by norm_num : (0:ℝ) ≤ 1/4)
  field_simp at y ⊢
  linarith only [y,z]

private theorem alhSum {m : ℕ} (hm : 1 ≤ m) :
    ahA (Icc 1 m) (3/8) ≤ 5 - 4*(1/(m:ℝ)^(1/4:ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have u : afJ (3/8) 1 = 1 := by simpa using afJSum (by norm_num : (0:ℝ)<3/8) (by decide : 0<1)
    norm_num [ahA,u]
  | succ m hm ih =>
    have mp : (0:ℝ) < m := by exact_mod_cast hm
    have term : afJ (3/8) (m+1) / (↑(m+1 : ℕ) : ℝ)^2 ≤
        4*(1/(m:ℝ)^(1/4:ℝ) - 1/((m:ℝ)+1)^(1/4:ℝ)) := by
      rw [sq, ← div_div]
      refine (div_le_div_of_nonneg_right (alhRatio (Nat.succ_pos m)) (Nat.cast_nonneg _)).trans ?_
      rw [Nat.cast_succ]
      exact alhStep mp
    unfold ahA at ih ⊢
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    rw [Nat.cast_succ] at term
    linarith only [term,ih]

theorem alhA {n : ℕ} (hn : 4 ≤ n) : ahA (Finset.Icc 1 (n-1)) (3/8) ≤ 5 :=
  (alhSum (by omega : 1 ≤ n-1)).trans (sub_le_self _ (by positivity))

private theorem alhTermPos (d : ℕ) : 0 ≤ alhTerm d := by
  by_cases h : d = 0
  · simp [h,alhTerm]
  exact div_nonneg (afJPos (by norm_num : (0:ℝ)<3/8) (Nat.pos_of_ne_zero h)).le
    (Nat.cast_nonneg _)

private theorem alhSmall {d : ℕ} (hd : 1 ≤ d) : alhTerm d ≤ 1 := by
  have dr : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (alhRatio hd).trans
    (div_le_self zero_le_one (Real.one_le_rpow dr (by norm_num)))

private theorem alhUnit {d : ℕ} (hd : 1 < d) :
    afJ (3/8) d + 1 ≤ (d:ℝ)^(3/4:ℝ) := by
  have dp : 0 < d := by omega
  have u : afJ (3/8) 1 = 1 := by simpa using afJSum (by norm_num : (0:ℝ)<3/8) (by decide : 0<1)
  have h := afJSum (by norm_num : (0:ℝ)<3/8) dp
  have sub : ({d,1}:Finset ℕ) ⊆ d.divisors := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [dp.ne']
  have b := sum_le_sum_of_subset_of_nonneg (f:=afJ (3/8)) sub
    (fun i hi _ => (afJPos (by norm_num : (0:ℝ)<3/8)
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 dp)).le)
  rw [sum_insert (by simp [hd.ne']),sum_singleton,u,h,show (2:ℝ)*(3/8)=3/4 by norm_num] at b
  exact b

private theorem alhTwo : alhTerm 2 ≤ 7/20 := by
  have h := alhUnit (by decide : 1 < 2)
  have b : (2:ℝ)^(3/4:ℝ) ≤ 17/10 := by
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2:ℝ)^(3/4:ℝ))
      (by norm_num : (0:ℝ) ≤ 17/10) (by decide : (4:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  unfold alhTerm
  push_cast at h ⊢
  linarith only [h,b]

private theorem alhOther {d : ℕ} (hd : 1 < d) : alhTerm d ≤ 12/25 := by
  let z := (25/16:ℝ)^4
  have zp : 0 < z := by unfold z; norm_num
  have t : z^(3/4:ℝ) = (25/16:ℝ)^3 := by
    unfold z
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 25/16)]
    norm_num
  have h : -1 ≤ (d:ℝ)/z - 1 := by linarith [div_nonneg (Nat.cast_nonneg d) zp.le]
  have b := rpow_one_add_le_one_add_mul_self h (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  rw [show 1+((d:ℝ)/z-1)=(d:ℝ)/z by ring,Real.div_rpow (Nat.cast_nonneg d) zp.le,t] at b
  unfold z at b
  have dp : 0 < d := by omega
  rw [alhTerm,div_le_iff₀ (by positivity : (0:ℝ)<d)]
  field_simp at b
  linarith only [b,alhUnit hd]

private theorem alhLarge {d : ℕ} (hd : 50^4 ≤ d) : alhTerm d ≤ 1/50 := by
  have r : (50:ℝ)^4 ≤ d := by exact_mod_cast hd
  refine (alhRatio (show 1 ≤ d by omega)).trans ?_
  apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
  refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) r (by norm_num : (0:ℝ)≤1/4))
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 50),
    show (↑(4:ℕ):ℝ)*(1/4:ℝ) = 1 by norm_num, Real.rpow_one]

/-- A list cover allows repeated divisors when p=q. -/
private theorem alhList (l : List ℕ) (s : Finset ℕ) (cover : ∀ d ∈ s, d ∈ l) :
    ∑ d ∈ s, alhTerm d ≤ (l.map alhTerm).sum := by
  induction l generalizing s with
  | nil =>
    have he : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      exact List.not_mem_nil (cover d hd)
    simp [he]
  | cons a l ih =>
    have sub : ∀ d ∈ s.erase a, d ∈ l := by
      intro d hd
      obtain ⟨ne,mem⟩ := mem_erase.mp hd
      exact (List.mem_cons.mp (cover d mem)).resolve_left ne
    rw [List.map_cons, List.sum_cons]
    calc
      _ ≤ alhTerm a + ∑ d ∈ s.erase a, alhTerm d := by
        by_cases h : a ∈ s
        · exact (Finset.add_sum_erase s alhTerm h).symm.le
        · rw [erase_eq_of_notMem h]
          exact le_add_of_nonneg_left (alhTermPos _)
      _ ≤ _ := add_le_add le_rfl (ih _ sub)

theorem alhB {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^15 ≤ 2*(p*q)) : ahB (2*(p*q)) (3/8) ≤ 12/5 := by
  have qg : 50^4 ≤ q := by
    by_contra! h
    have u := Nat.mul_le_mul (le.trans h.le) h.le
    omega
  have pq := Nat.le_mul_of_pos_left q hp.pos
  have cover : ∀ d ∈ (2*(p*q)).divisors, d ∈ [1,2,p,2*p,q,2*q,p*q,2*(p*q)] := by
    intro d hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hy
    rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;> simp
  refine (alhList _ _ cover).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  linarith only [alhSmall (by decide : 1 ≤ 1), alhTwo, alhOther (show 1 < p by omega),
    alhOther (show 1 < 2*p by omega), alhLarge qg, alhLarge (show 50^4 ≤ 2*q by omega),
    alhLarge (qg.trans pq), alhLarge (show 50^4 ≤ 2*(p*q) by omega)]

#print axioms alhA
#print axioms alhB
end Pairing.Work.Growth
