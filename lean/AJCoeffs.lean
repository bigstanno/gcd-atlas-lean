import AIMain

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1300000

private def ajTerm (d : ℕ) : ℝ := afJ (2/5) d / (d:ℝ)

private theorem ajRatio {d : ℕ} (hd : 1 ≤ d) :
    ajTerm d ≤ 1 / (d:ℝ)^(1/5:ℝ) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [ajTerm, div_le_div_iff₀ dp (by positivity)]
  refine (mul_le_mul_of_nonneg_right (ahJLe hd (by norm_num : (0:ℝ)<2/5))
    (by positivity : 0 ≤ (d:ℝ)^(1/5:ℝ))).trans_eq ?_
  rw [← Real.rpow_add dp, show (2:ℝ)*(2/5)+1/5 = 1 by norm_num, Real.rpow_one, one_mul]

/-- The fifth-root tangent gives a summable bound with explicit endpoints. -/
private theorem ajStep {x : ℝ} (hx : 0 < x) :
    (1/(x+1)^(1/5:ℝ))/(x+1) ≤ 5 * (1/x^(1/5:ℝ) - 1/(x+1)^(1/5:ℝ)) := by
  have xp : 0 < x+1 := by positivity
  have h : -1 ≤ -(1 / (x+1)) := by
    have t : (1:ℝ)/(x+1) ≤ 1 := (div_le_one xp).mpr (by linarith)
    linarith only [t]
  have y := rpow_one_add_le_one_add_mul_self h (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num)
  rw [show 1+ -(1/(x+1)) = x/(x+1) by field_simp; ring, Real.div_rpow hx.le xp.le] at y
  have z := Real.rpow_le_rpow hx.le (show x ≤ x+1 by linarith) (by norm_num : (0:ℝ) ≤ 1/5)
  field_simp at y ⊢
  linarith only [y,z]

private theorem ajSum {m : ℕ} (hm : 1 ≤ m) :
    ahA (Icc 1 m) (2/5) ≤ 6 - 5*(1/(m:ℝ)^(1/5:ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have u : afJ (2/5) 1 = 1 := by simpa using afJSum (by norm_num : (0:ℝ)<2/5) (by decide : 0<1)
    norm_num [ahA,u]
  | succ m hm ih =>
    have mp : (0:ℝ) < m := by exact_mod_cast hm
    have term : afJ (2/5) (m+1) / (↑(m+1 : ℕ) : ℝ)^2 ≤
        5*(1/(m:ℝ)^(1/5:ℝ) - 1/((m:ℝ)+1)^(1/5:ℝ)) := by
      rw [sq, ← div_div]
      refine (div_le_div_of_nonneg_right (ajRatio (Nat.succ_pos m)) (Nat.cast_nonneg _)).trans ?_
      rw [Nat.cast_succ]
      exact ajStep mp
    unfold ahA at ih ⊢
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    rw [Nat.cast_succ] at term
    linarith only [term,ih]

theorem ajA {n : ℕ} (hn : 4 ≤ n) : ahA (Finset.Icc 1 (n-1)) (2/5) ≤ 6 :=
  (ajSum (by omega : 1 ≤ n-1)).trans (sub_le_self _ (by positivity))

private theorem ajTermPos (d : ℕ) : 0 ≤ ajTerm d := by
  by_cases h : d = 0
  · simp [h,ajTerm]
  exact div_nonneg (afJPos (by norm_num : (0:ℝ)<2/5) (Nat.pos_of_ne_zero h)).le
    (Nat.cast_nonneg _)

private theorem ajSmall {d : ℕ} (hd : 1 ≤ d) : ajTerm d ≤ 1 := by
  have dr : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (ajRatio hd).trans
    (div_le_self zero_le_one (Real.one_le_rpow dr (by norm_num)))

private theorem ajTwo : ajTerm 2 ≤ 1/2 := by
  have h := afJSum (by norm_num : (0:ℝ)<2/5) (by decide : 0<2)
  have u : afJ (2/5) 1 = 1 := by simpa using afJSum (by norm_num : (0:ℝ)<2/5) (by decide : 0<1)
  rw [Nat.Prime.divisors Nat.prime_two, sum_insert (by decide), sum_singleton, u] at h
  have b : (2:ℝ)^(2*(2/5:ℝ)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (2:ℝ)*(2/5) ≤ 1)).trans_eq (Real.rpow_one _)
  unfold ajTerm
  push_cast at h ⊢
  linarith only [h,b]

private theorem ajLarge {d : ℕ} (hd : 10^5 ≤ d) : ajTerm d ≤ 1/10 := by
  have r : (10:ℝ)^5 ≤ d := by exact_mod_cast hd
  refine (ajRatio (show 1 ≤ d by omega)).trans ?_
  apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
  refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) r (by norm_num : (0:ℝ)≤1/5))
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10),
    show (↑(5:ℕ):ℝ)*(1/5:ℝ) = 1 by norm_num, Real.rpow_one]

/-- A list cover allows repeated divisors when p=q. -/
private theorem ajList (l : List ℕ) (s : Finset ℕ) (cover : ∀ d ∈ s, d ∈ l) :
    ∑ d ∈ s, ajTerm d ≤ (l.map ajTerm).sum := by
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
      _ ≤ ajTerm a + ∑ d ∈ s.erase a, ajTerm d := by
        by_cases h : a ∈ s
        · exact (Finset.add_sum_erase s ajTerm h).symm.le
        · rw [erase_eq_of_notMem h]
          exact le_add_of_nonneg_left (ajTermPos _)
      _ ≤ _ := add_le_add le_rfl (ih _ sub)

theorem ajB {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^19 ≤ 2*(p*q)) : ahB (2*(p*q)) (2/5) ≤ 4 := by
  have qg : 10^5 ≤ q := by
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
  refine (ajList _ _ cover).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  linarith only [ajSmall (by decide : 1 ≤ 1), ajTwo, ajSmall (show 1 ≤ p by omega),
    ajSmall (show 1 ≤ 2*p by omega), ajLarge qg, ajLarge (show 10^5 ≤ 2*q by omega),
    ajLarge (qg.trans pq), ajLarge (show 10^5 ≤ 2*(p*q) by omega)]

#print axioms ajA
#print axioms ajB
end Pairing.Work.Growth
