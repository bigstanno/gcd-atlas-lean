import ALHMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2400000
variable {p q n : ℕ} {a : ℝ} {K : Finset ℕ}
private def amhTerm (d : ℕ) : ℝ := afJ (3/8) d / (d:ℝ)

private theorem amhRatio {d : ℕ} (hd : 1 ≤ d) :
    amhTerm d ≤ 1 / (d:ℝ)^(1/4:ℝ) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  rw [amhTerm, div_le_div_iff₀ dp (by positivity)]
  refine (mul_le_mul_of_nonneg_right (ahJLe hd (by norm_num : (0:ℝ)<3/8))
    (by positivity : 0 ≤ (d:ℝ)^(1/4:ℝ))).trans_eq ?_
  rw [← Real.rpow_add dp, show (2:ℝ)*(3/8)+1/4 = 1 by norm_num, Real.rpow_one, one_mul]

private theorem amhTermPos (d : ℕ) : 0 ≤ amhTerm d := by
  by_cases h : d = 0
  · simp [h,amhTerm]
  exact div_nonneg (afJPos (by norm_num : (0:ℝ)<3/8) (Nat.pos_of_ne_zero h)).le
    (Nat.cast_nonneg _)

private theorem amhSmall {d : ℕ} (hd : 1 ≤ d) : amhTerm d ≤ 1 := by
  have dr : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (amhRatio hd).trans
    (div_le_self zero_le_one (Real.one_le_rpow dr (by norm_num)))

private theorem amhUnit {d : ℕ} (hd : 1 < d) :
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

private theorem amhTwo : amhTerm 2 ≤ 7/20 := by
  have h := amhUnit (by decide : 1 < 2)
  have b : (2:ℝ)^(3/4:ℝ) ≤ 17/10 := by
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2:ℝ)^(3/4:ℝ))
      (by norm_num : (0:ℝ) ≤ 17/10) (by decide : (4:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  unfold amhTerm
  push_cast at h ⊢
  linarith only [h,b]

private theorem amhOther {d : ℕ} (hd : 1 < d) : amhTerm d ≤ 12/25 := by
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
  rw [amhTerm,div_le_iff₀ (by positivity : (0:ℝ)<d)]
  field_simp at b
  linarith only [b,amhUnit hd]

private theorem amhLarge {d : ℕ} (r : ℕ) (hr : 0 < r) (hd : r^4 ≤ d) :
    amhTerm d ≤ 1 / (r:ℝ) := by
  have b : (r:ℝ)^4 ≤ d := by exact_mod_cast hd
  have pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  refine (amhRatio pos).trans ?_
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) b (by norm_num : (0:ℝ)≤1/4))
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show (↑(4:ℕ):ℝ)*(1/4:ℝ) = 1 by norm_num, Real.rpow_one]

/-- A list cover allows repeated divisors when p=q. -/
private theorem amhList (l : List ℕ) (s : Finset ℕ) (cover : ∀ d ∈ s, d ∈ l) :
    ∑ d ∈ s, amhTerm d ≤ (l.map amhTerm).sum := by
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
      _ ≤ amhTerm a + ∑ d ∈ s.erase a, amhTerm d := by
        by_cases h : a ∈ s
        · exact (Finset.add_sum_erase s amhTerm h).symm.le
        · rw [erase_eq_of_notMem h]
          exact le_add_of_nonneg_left (amhTermPos _)
      _ ≤ _ := add_le_add le_rfl (ih _ sub)

theorem amhB {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^11 ≤ 2*(p*q)) : ahB (2*(p*q)) (3/8) ≤
      if 16384 ≤ 2*p then (7/4:ℝ) else 12/5 := by
  have qg : 21^4 ≤ q := by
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
  refine (amhList _ _ cover).trans ?_
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  split
  · rename_i large
    linarith only [amhSmall (by decide : 1 ≤ 1), amhTwo,
      amhLarge 9 (by decide) (show 9^4 ≤ p by omega),
      amhLarge 11 (by decide) (show 11^4 ≤ 2*p by omega),
      amhLarge 21 (by decide) qg, amhLarge 21 (by decide) (show 21^4 ≤ 2*q by omega),
      amhLarge 21 (by decide) (qg.trans pq),
      amhLarge 21 (by decide) (show 21^4 ≤ 2*(p*q) by omega)]
  · rename_i small
    have r : 48^4 ≤ q := by
      by_contra! h
      have u := Nat.mul_le_mul (show p ≤ 8192 by omega) h.le
      omega
    linarith only [amhSmall (by decide : 1 ≤ 1), amhTwo, amhOther (show 1 < p by omega),
      amhOther (show 1 < 2*p by omega), amhLarge 48 (by decide) r,
      amhLarge 48 (by decide) (show 48^4 ≤ 2*q by omega),
      amhLarge 48 (by decide) (r.trans pq), amhLarge 48 (by decide) (show 48^4 ≤ 2*(p*q) by omega)]

#print axioms amhB
end Pairing.Work.Growth
