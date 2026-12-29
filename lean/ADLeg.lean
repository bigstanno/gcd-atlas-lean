import ACSecond

namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1200000

def adTail (p q : ℕ) : Finset ℕ := {p,2*p,q,2*q,p*q,2*(p*q)}

def adBox (p q : ℕ) := insert ((2,0) : ℕ × ℕ) ((adTail p q) ×ˢ range (2*(p*q)))

private theorem adSplitDiv {d p n : ℕ} (hp : p.Prime) (h : d ∣ p*n) :
    d ∣ n ∨ ∃ a, a ∣ n ∧ d = p*a := by
  by_cases e : p ∣ d
  · obtain ⟨a,rfl⟩ := e
    exact Or.inr ⟨a,(Nat.mul_dvd_mul_iff_left hp.pos).mp h,rfl⟩
  · exact Or.inl ((hp.coprime_iff_not_dvd.mpr e).symm.dvd_of_dvd_mul_left h)

private theorem adChoices {d p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : d ∣ 2*(p*q)) (hd : 1 < d) : d = 2 ∨ d ∈ adTail p q := by
  have pq {k : ℕ} (hk : k ∣ p*q) : k = 1 ∨ k = p ∨ k = q ∨ k = p*q := by
    rcases adSplitDiv hp hk with hq'|⟨a,ha,rfl⟩
    · rcases (Nat.dvd_prime hq).mp hq' with h'|h' <;> simp [h']
    · rcases (Nat.dvd_prime hq).mp ha with rfl|rfl <;> simp
  rcases adSplitDiv Nat.prime_two h with h'|⟨a,ha,rfl⟩
  · rcases pq h' with rfl|rfl|rfl|rfl
    · omega
    all_goals simp [adTail]
  · rcases pq ha with rfl|rfl|rfl|rfl <;> simp [adTail]

/-- Record the reduced denominator and the reduced numerator minus one.
When the denominator is two, positivity and properness force numerator one. -/
theorem adLeg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    ∃ f : Fin m → ℕ × ℕ, Function.Injective f ∧ (∀ i, f i ∈ adBox p q) ∧
      ∀ i : Fin m, aaDen i m = (f i).1 * ((f i).2 + 1) := by
  intro m
  let n := 2*(p*q)
  have np : 0 < n := by unfold n; have := Nat.mul_le_mul pg (pg.trans le); omega
  have mn : m+1 = n := Nat.sub_add_cancel np
  let g (i : Fin m) := Nat.gcd (i.val+1) n
  let c (i : Fin m) := n / g i
  let u (i : Fin m) := (i.val+1) / g i
  have gp (i : Fin m) : 0 < g i := Nat.gcd_pos_of_pos_right _ np
  have ce (i : Fin m) : c i * g i = n := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ue (i : Fin m) : u i * g i = i.val+1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have up (i : Fin m) : 0 < u i :=
    Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Nat.gcd_dvd_left _ _)) (gp i)
  have uc (i : Fin m) : u i < c i := by
    apply lt_of_mul_lt_mul_right _ (gp i).le
    rw [ue,ce]
    omega
  have cp (i : Fin m) : 1 < c i := lt_of_le_of_lt (up i) (uc i)
  have recov (i : Fin m) : u i - 1 + 1 = u i := Nat.sub_add_cancel (up i)
  refine ⟨fun i => (c i, u i - 1), ?_, ?_, ?_⟩
  · intro i j h
    obtain ⟨hc,hu⟩ := Prod.mk.inj h
    have gg : g i = g j := by
      apply Nat.eq_of_mul_eq_mul_left (by have := cp i; omega : 0 < c i)
      rw [ce,hc,ce]
    have uu : u i = u j := by rw [← recov i, hu, recov j]
    apply Fin.ext
    apply Nat.succ.inj
    change i.val+1 = j.val+1
    rw [← ue i, ← ue j, gg, uu]
  · intro i
    have cn : c i ∣ n := ⟨g i,(ce i).symm⟩
    have ui := up i
    have lt := uc i
    rcases adChoices hp hq cn (cp i) with e|e
    · exact mem_insert.mpr (Or.inl (Prod.ext e (show u i - 1 = 0 by omega)))
    · have hi := Nat.le_of_dvd np cn
      exact mem_insert.mpr (Or.inr (mem_product.mpr ⟨e,mem_range.mpr
        (show u i - 1 < n by omega)⟩))
  · intro i
    change aaDen i m = c i * (u i - 1 + 1)
    rw [recov,aaDen,mn]
    have he : (i.val+1)*n = (c i * u i)*(g i)^2 := by
      calc
        _ = (u i*g i)*(c i*g i) := by rw [ue,ce]
        _ = _ := by ring
    rw [he]
    exact Nat.mul_div_cancel _ (pow_pos (gp i) 2)

#print axioms adLeg
end Pairing.Work.Growth
