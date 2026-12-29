import ZCap

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2200000

/-- For two odd prime factors, including repeated factors, Study 03
    uses the smaller factor and multiplicity three. -/
theorem zLabel {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    Study03.ell (2*(p*q)) = p ∧ Study03.mult (2*(p*q)) = 3 := by
  have special : Study03.special (2*(p*q)) := by
    obtain ⟨k,hk⟩ := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
    change 2*(p*q) % 4 = 2
    omega
  have big : 2 ≤ p*q := hp.two_le.trans
    (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) (dvd_mul_right p q))
  have mf : (p*q).minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
    have h := Nat.minFac_prime (show p*q ≠ 1 by omega)
    rcases h.dvd_mul.mp (Nat.minFac_dvd (p*q)) with d | d
    · exact ((Nat.dvd_prime hp).mp d |>.resolve_left h.ne_one).symm.le
    · exact le.trans ((Nat.dvd_prime hq).mp d |>.resolve_left h.ne_one).symm.le
  have part : Study03.part (2*(p*q)) = p*q := by
    rw [Study03.part,ite_eq_left special]
    omega
  exact ⟨by rw [Study03.ell,part,mf],by rw [Study03.mult,ite_eq_left special]⟩

#print axioms zCap
#print axioms zLabel
end Pairing.Work.Growth
