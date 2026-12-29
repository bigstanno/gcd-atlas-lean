import ZMassH

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2200000

/-- Allow a list with repetitions when majorizing a sum of nonnegative terms. -/
private theorem zmList (l : List ℕ) (s : Finset ℕ) (cover : ∀ d ∈ s, d ∈ l) :
    ∑ d ∈ s, zH d ≤ (l.map zH).sum := by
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
      _ ≤ zH a + ∑ d ∈ s.erase a, zH d := by
        by_cases h : a ∈ s
        · exact (Finset.add_sum_erase s zH h).symm.le
        · rw [erase_eq_of_notMem h]
          exact le_add_of_nonneg_left (zH_nonneg _)
      _ ≤ _ := add_le_add le_rfl (ih _ sub)

private theorem zmCover {n : ℕ} (hn : 0 < n) (l : List ℕ)
    (cover : ∀ d ∈ n.divisors, d ∈ 1 :: l) :
    Study03.massV n ≤ (l.map zH).sum := by
  have one : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
  have zero : zH 1 = 0 := by simp [zH]
  have upper := Study03.div_bound n
  simp only [← zH_eq] at upper
  rw [← Finset.add_sum_erase _ zH one,zero,zero_add] at upper
  apply upper.trans
  apply zmList
  intro d hd
  obtain ⟨ne,mem⟩ := mem_erase.mp hd
  exact (List.mem_cons.mp (cover d mem)).resolve_left ne

private theorem zmDivisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (d : ℕ) (hd : d ∈ (2*(p*q)).divisors) :
    d ∈ [1,2,p,2*p,q,2*q,p*q,2*(p*q)] := by
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hb
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;> simp

/-- Seven possible nontrivial reduced denominators. This upper bound also
    holds when p=q, where two terms are counted twice. -/
theorem zMass {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pg : 3 ≤ p) (le : p ≤ q) :
    Study03.massV (2*(p*q)) ≤ zH 2 + zH p + zH (2*p) + zH q + zH (2*q) +
      zH (p*q) + zH (2*(p*q)) := by
  have pos : 0 < 2*(p*q) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  have a := zmCover pos [2,p,2*p,q,2*q,p*q,2*(p*q)] (zmDivisors hp hq)
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using a

/-- For a repeated prime, retain one copy of each denominator. -/
theorem zMassSquare {p : ℕ} (hp : p.Prime) (pg : 3 ≤ p) :
    Study03.massV (2*(p*p)) ≤ zH 2 + zH p + zH (2*p) + zH (p*p) + zH (2*(p*p)) := by
  have pos : 0 < 2*(p*p) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  have cover (d : ℕ) (hd : d ∈ (2*(p*p)).divisors) :
      d ∈ [1,2,p,2*p,p*p,2*(p*p)] := by
    have h := zmDivisors hp hp d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  have a := zmCover pos [2,p,2*p,p*p,2*(p*p)] cover
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using a

#print axioms zMass
#print axioms zMassSquare
end Pairing.Work.Growth
