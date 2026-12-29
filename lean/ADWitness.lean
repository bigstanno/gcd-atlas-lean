import ACSecond

namespace Pairing.Work.Growth

open Finset
set_option maxHeartbeats 1100000

/-- The labels t and t*b in a graph of size t*c give root lcm(b,c). -/
private theorem adByScale {n t b c r : ℕ} (ht : 0 < t) (hb : 1 < b)
    (bc : b < c) (hn : n = t*c) (eq : b*c = r * Nat.gcd b c) :
    r^2 ∈ acXs (n-1) := by
  have tb : t < t*b := by simpa using Nat.mul_lt_mul_of_pos_left hb ht
  have tn : t*b < n := hn.symm ▸ Nat.mul_lt_mul_of_pos_left bc ht
  let i : Fin (n-1) := ⟨t-1, by omega⟩
  let j : Fin (n-1) := ⟨t*b-1, by omega⟩
  have ne : i ≠ j := by
    intro e
    have f : t-1 = t*b-1 := congrArg Fin.val e
    omega
  refine mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _,ne⟩, ?_⟩
  change acRoot (n-1) (t-1) (t*b-1) ^ 2 = r^2
  congr 1
  have g (a : ℕ) : Nat.gcd t (t*a) = t := by
    simp
  unfold acRoot
  rw [Nat.sub_add_cancel ht, Nat.sub_add_cancel (by omega : 1 ≤ t*b),
    Nat.sub_add_cancel (by omega : 1 ≤ n), hn, g b, g c, Nat.gcd_mul_left]
  apply Nat.div_eq_of_eq_mul_left
  · exact Nat.mul_pos ht (Nat.mul_pos ht (Nat.mul_pos ht (Nat.gcd_pos_of_pos_left c (by omega))))
  · calc
      t * (t*b) * (t*c) = (b*c)*t^3 := by ring
      _ = _ := by rw [eq]; ring

private theorem adByPrime {n t a b : ℕ} (hp : a.Prime) (ht : 0 < t)
    (hb : 1 < b) (ba : b < a) (hn : n = t*a) :
    (b*a)^2 ∈ acXs (n-1) := by
  apply adByScale ht hb ba hn
  rw [(Nat.coprime_of_lt_prime (by omega) ba hp).symm.gcd_eq_one, mul_one]

private theorem adFar {n k : ℕ} (hn : 2 < n) (hk : k < n) :
    ∃ d ∈ acXs (n-1), k^2 < d := by
  refine ⟨((n-1)*n)^2, adByScale (t:=1) (by decide) (by omega : 1 < n-1)
    (by omega : n-1 < n) (one_mul n).symm ?_, ?_⟩
  · have h : Nat.gcd (n-1) n = 1 := by
      have e : Nat.Coprime (n-1) ((n-1)+1) := Nat.coprime_self_add_right.mpr (by simp)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
      exact e.gcd_eq_one
    rw [h,mul_one]
  · exact Nat.pow_lt_pow_left (lt_of_lt_of_le hk (Nat.le_mul_of_pos_left n (by omega))) (by decide)

/-- Realized small squares and a larger witness for the first two observed knots. -/
theorem adWitness {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    (2*p)^2 ∈ acXs m ∧ (2*q)^2 ∈ acXs m ∧
    (3 < p → (3*p)^2 ∈ acXs m) ∧ (p = 3 → (12:ℕ)^2 ∈ acXs m) ∧
    (p = 3 → q = 3 → (9:ℕ)^2 ∈ acXs m) ∧
    (∃ d ∈ acXs m, (4*p)^2 < d) := by
  dsimp only
  have bound : 4*p < 2*(p*q) := by
    have h := Nat.mul_lt_mul_of_pos_left (by omega : 2 < q) hp.pos
    omega
  refine ⟨adByPrime hp (t:=2*q) (by omega) (by decide) (by omega) (by ring),
    adByPrime hq (t:=2*p) (by omega) (by decide) (by omega) (by ring),
    fun h => adByPrime hp (t:=2*q) (by omega) (by decide) h (by ring),
    ?_,?_,adFar (by omega) bound⟩
  · intro h
    subst p
    exact adByScale hq.pos (by decide : 1 < 4) (by decide : 4 < 6) (by ring) (by decide)
  · rintro rfl rfl
    decide +kernel

#print axioms adWitness

end Pairing.Work.Growth
