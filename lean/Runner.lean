import Spec

namespace Pairing.Work.Growth.Dichotomy

variable {n i j t r : ℕ}

/-- If a label divides the new vertex, its cost is the complementary factor. -/
private theorem divCost (hi : 0 < i) (e : r * i = n) : cost n i = r := by
  have d : i ∣ n := ⟨r, by rw [mul_comm, e]⟩
  rw [cost, Nat.gcd_eq_left d, Nat.div_self hi, one_mul]
  exact Nat.eq_of_mul_eq_mul_right hi ((Nat.div_mul_cancel d).trans e.symm)

/-- Strip the common factor of an incident edge. -/
private theorem splitCost (hi : 0 < i) (lt : i < n) :
    ∃ k r d : ℕ, 0 < k ∧ n.minFac ≤ r ∧ 0 < d ∧
      k*d = i ∧ r*d = n ∧ cost n i = k*r ∧ d = Nat.gcd i n := by
  let d := Nat.gcd i n
  have di : d ∣ i := Nat.gcd_dvd_left _ _
  have dn : d ∣ n := Nat.gcd_dvd_right _ _
  have dp := Nat.pos_of_dvd_of_pos di hi
  have hp := Nat.div_pos (Nat.le_of_dvd hi di) dp
  have e := Nat.div_mul_cancel di
  have f := Nat.div_mul_cancel dn
  have cmp : i / d < n / d := Nat.lt_of_mul_lt_mul_right (by rw [e, f]; exact lt)
  exact ⟨i/d, n/d, d, hp, Nat.minFac_le_of_dvd (by omega) (Nat.div_dvd_of_dvd dn),
    dp, e, f, rfl, rfl⟩

/-- Apart from the top label, a cost at most twice the first prime can
    only come from a divisor or from doubling that top label. -/
private theorem nextCost (hp : 2 ≤ n.minFac) (top : n.minFac*t = n)
    (hi : 0 < i) (lt : i < n) (ne : i ≠ t) :
    (∃ r : ℕ, n.minFac < r ∧ r*i = n ∧ cost n i = r) ∨
    (2*n.minFac ≤ cost n i ∧ (cost n i ≤ 2*n.minFac → i = 2*t)) := by
  obtain ⟨k,r,d,hk,hr,hd,a,b,c,_⟩ := splitCost hi lt
  by_cases h : k = 1
  · rw [h, one_mul] at a c
    rw [a] at b
    have nr : r ≠ n.minFac := by
      intro he
      rw [he] at b
      exact ne (Nat.eq_of_mul_eq_mul_left (by omega) (b.trans top.symm))
    exact Or.inl ⟨r,by omega,b,c⟩
  · have large := Nat.mul_le_mul_right r (show 2 ≤ k by omega)
    refine Or.inr ⟨by omega, fun le => ?_⟩
    have eq : r = n.minFac := by omega
    have kt : k ≤ 2 := Nat.le_of_mul_le_mul_right (by rw [← c, eq]; exact le) (by omega)
    rw [eq] at b
    have dt := Nat.eq_of_mul_eq_mul_left (by omega) (b.trans top.symm)
    rw [show k = 2 by omega, dt] at a
    exact a.symm

/-- A doubling neighbour of the top label always has cost twice as large. -/
private theorem doubleCost (hp : 2 ≤ n.minFac) (top : n.minFac*t = n)
    (ht : 0 < t) (hi : 0 < i) (lt : i < n) (dou : i = 2*t ∨ t = 2*i) :
    cost n i = 2*n.minFac := by
  rcases dou with h|h
  · obtain ⟨k,r,d,_,hr,_,a,b,c,g⟩ := splitCost hi lt
    have td : t ∣ d := by
      rw [g]
      exact Nat.dvd_gcd ⟨2, by omega⟩ ⟨n.minFac, by rw [mul_comm, top]⟩
    have dn : d ≤ t := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right d hr).trans (b.trans top.symm).le) (by omega)
    have dt := le_antisymm dn (Nat.le_of_dvd (by omega) td)
    rw [dt] at a b
    rw [c, Nat.eq_of_mul_eq_mul_right ht (a.trans h), Nat.eq_of_mul_eq_mul_right ht (b.trans top.symm)]
  · apply divCost hi
    rw [mul_comm 2, mul_assoc, ← h, top]

/-- Every divisor strictly between the first prime and its double is prime. -/
private theorem nearPrime (hp : 2 ≤ n.minFac) (rd : r ∣ n)
    (lo : n.minFac < r) (hi : r < 2*n.minFac) : r.Prime := by
  have d := Nat.minFac_dvd r
  have a := Nat.minFac_le_of_dvd (Nat.minFac_prime (show r ≠ 1 by omega)).two_le (dvd_trans d rd)
  have e := Nat.div_mul_cancel d
  have one : r / r.minFac = 1 := by
    have le : r / r.minFac < 2 := Nat.lt_of_mul_lt_mul_right (by rw [e]; omega)
    have pos := Nat.div_pos (Nat.le_of_dvd (by omega) d) (by omega)
    omega
  rw [one, one_mul] at e
  exact e ▸ Nat.minFac_prime (show r ≠ 1 by omega)

/-- A doubling runner-up rules out any divisor strictly between the
    smallest prime and twice that prime. -/
private theorem forward (hp : 2 ≤ n.minFac) (top : n.minFac*t = n)
    (ht : 0 < t) (hj : 0 < j) (lt : j < n)
    (best : ∀ i : ℕ, 0 < i → i < n → i ≠ t → cost n j ≤ cost n i)
    (dou : j = 2*t ∨ t = 2*j) : IsPersistent n := by
  have exactCost := doubleCost hp top ht hj lt dou
  have none (r : ℕ) (rd : r ∣ n) (bounds : n.minFac < r ∧ r < 2*n.minFac) : False := by
    have h := Nat.mul_div_cancel' rd
    have positive := Nat.div_pos (Nat.le_of_dvd (show 0 < n by omega) rd) (by omega)
    have neq : n / r ≠ t := by
      intro e
      rw [e] at h
      have := Nat.eq_of_mul_eq_mul_right ht (h.trans top.symm)
      omega
    have cmp := best _ positive (Nat.div_lt_self (by omega) (by omega)) neq
    rw [divCost positive h, exactCost] at cmp
    omega
  by_cases even : 2 ∣ n
  · have ep := (Nat.minFac_eq_two_iff n).mpr even
    rw [ep] at top
    have four : 4 ∣ n := by
      rcases dou with a|a
      · omega
      · exact ⟨j, by omega⟩
    exact Or.inl ⟨even,four,fun bad => none 3 bad (by omega)⟩
  · exact Or.inr ⟨even, fun r _ rd => none r rd⟩

private theorem reverse (hp : 2 ≤ n.minFac) (top : n.minFac*t = n)
    (ht : 0 < t) (hj : 0 < j) (lt : j < n) (ne : j ≠ t)
    (best : ∀ i : ℕ, 0 < i → i < n → i ≠ t → cost n j ≤ cost n i)
    (pers : IsPersistent n) : j = 2*t ∨ t = 2*j := by
  have le : cost n j ≤ 2*n.minFac := by
    have candidate : ∃ i : ℕ, 0 < i ∧ i < n ∧ (i = 2*t ∨ t = 2*i) := by
      rcases pers with ⟨he,⟨i,hi⟩,_⟩|⟨ho,_⟩
      · rw [(Nat.minFac_eq_two_iff n).mpr he] at top
        exact ⟨i,by omega,by omega,Or.inr (by omega)⟩
      · have odd : n.minFac ≠ 2 := mt (Nat.minFac_eq_two_iff n).mp ho
        refine ⟨2*t,by omega,?_,Or.inl rfl⟩
        exact (Nat.mul_lt_mul_of_pos_right (by omega : 2 < n.minFac) ht).trans_eq top
    obtain ⟨i,hp',lt',dou⟩ := candidate
    have cmp := best i hp' lt' (by omega)
    rwa [doubleCost hp top ht hp' lt' dou] at cmp
  rcases nextCost hp top hj lt ne with ⟨r,hr,b,c⟩|⟨_,d⟩
  · have rd : r ∣ n := ⟨j, b.symm⟩
    have eq : r = 2*n.minFac := by
      by_contra h
      have hi : r < 2*n.minFac := by omega
      rcases pers with ⟨he,_,no3⟩|⟨_,forbidden⟩
      · have := (Nat.minFac_eq_two_iff n).mpr he
        rw [show r = 3 by omega] at rd
        exact no3 rd
      · exact forbidden r (nearPrime hp rd hr hi) rd ⟨hr,hi⟩
    rw [eq, mul_comm 2, mul_assoc] at b
    exact Or.inr (Nat.eq_of_mul_eq_mul_left (by omega) (top.trans b.symm))
  · exact Or.inl (d le)

/-- The best incident label is unique. Every second-best label doubles
    it, or is its half, exactly in the persistent class. -/
theorem runner {n : ℕ} (hn : 4 ≤ n) :
    ∃ t : ℕ, (0 < t ∧ t < n) ∧
      (∀ i : ℕ, 0 < i → i < n → i ≠ t → cost n t < cost n i) ∧
      (∀ j : ℕ, 0 < j → j < n → j ≠ t →
        (∀ i : ℕ, 0 < i → i < n → i ≠ t → cost n j ≤ cost n i) →
        ((j = 2*t ∨ t = 2*j) ↔ IsPersistent n)) := by
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have pd := Nat.minFac_dvd n
  have ht := Nat.div_pos (Nat.le_of_dvd (show 0 < n by omega) pd) (by omega)
  have top := Nat.mul_div_cancel' pd
  refine ⟨n / n.minFac, ⟨ht, Nat.div_lt_self (by omega) hp⟩, ?_, ?_⟩
  · intro i hi lt ne
    rw [divCost ht top]
    rcases nextCost hp top hi lt ne with ⟨r,hr,_,c⟩ | ⟨_,_⟩ <;> omega
  · intro j hj lt ne best
    exact ⟨forward hp top ht hj lt best, reverse hp top ht hj lt ne best⟩

#print axioms runner
end Pairing.Work.Growth.Dichotomy
