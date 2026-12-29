import ACSecond
namespace Pairing.Work.Growth

/-- Candidate second distinct root for the graph of size 2pq. -/
def adNext (p q : ℕ) : ℕ :=
  if p = 3 then (if q = 3 then 9 else min (2*q) 12)
  else (if p = q then 3*p else min (2*q) (3*p))

private theorem adLargeFactor {p q c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : 2 < c) (cn : c ∣ 2*(p*q)) : p ∣ c ∨ q ∣ c := by
  by_contra! h
  have cop := (hp.coprime_iff_not_dvd.mpr h.1).mul_left (hq.coprime_iff_not_dvd.mpr h.2)
  have dv : c ∣ 2 := cop.symm.dvd_of_dvd_mul_right cn
  exact hc.not_ge (Nat.le_of_dvd (by decide) dv)

/-- A multiple of a prime with a proper nontrivial divisor starts at twice the prime. -/
private theorem adMultiples {r u b : ℕ} (hu : u.Prime) (ur : u ∣ r)
    (hb : 1 < b) (bl : b < r) (br : b ∣ r) :
    r = 2*u ∨ r = 3*u ∨ 4*u ≤ r := by
  have ne : r ≠ u := by
    rintro rfl
    rcases (Nat.dvd_prime hu).mp br with h|h <;> omega
  obtain ⟨k,hk⟩ := ur
  by_cases large : 4 ≤ k
  · exact Or.inr (Or.inr (hk ▸ (by simpa [mul_comm] using Nat.mul_le_mul_right u large : 4*u ≤ u*k)))
  interval_cases k <;> rw [mul_comm u] at hk <;> omega

/-- For 6q with q > 3 prime, a normalized largest label that divides 9
must be 3. Its proposed middle label 2 cannot divide 9. -/
private theorem adNoNine {b c q : ℕ} (hq : q.Prime) (ne : q ≠ 3)
    (hb : 1 < b) (bc : b < c) (cn : c ∣ 2*(3*q)) (br : b ∣ 9) (cr : c ∣ 9) : False := by
  have hl : 3 ≤ c := by omega
  have hu : c ≤ 9 := Nat.le_of_dvd (by decide) cr
  interval_cases c <;> norm_num at cr
  · have e : b = 2 := by omega
    subst b
    norm_num at br
  · have dvd : 3 ∣ 2*q := by
      apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
      rw [mul_left_comm 3 2]
      exact cn
    have d := ((by decide : Nat.Prime 3).dvd_mul.mp dvd).resolve_left (by decide)
    exact ne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp d).symm

/-- In any normalized triangle the root is the first candidate or at
least the second. The smaller label is used only through its positivity. -/
theorem adLower {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (hr : 0 < r) (ha : 0 < a) (ab : a < b) (bc : b < c)
    (cn : c ∣ 2*(p*q)) (ar : a ∣ r) (br : b ∣ r) (cr : c ∣ r) :
    r = 2*p ∨ adNext p q ≤ r := by
  have _ := ar
  have hb : 1 < b := by omega
  have bl := bc.trans_le (Nat.le_of_dvd hr cr)
  have no : p = 3 → q ≠ 3 → r ≠ 9 := by
    rintro rfl nq rfl
    exact adNoNine hq nq hb bc cn br cr
  rcases adLargeFactor hp hq (by omega) cn with dv|dv
  · have h := adMultiples hp (dv.trans cr) hb bl br
    unfold adNext
    split_ifs <;> omega
  · have h := adMultiples hq (dv.trans cr) hb bl br
    unfold adNext
    split_ifs <;> omega

#print axioms adLower
end Pairing.Work.Growth
