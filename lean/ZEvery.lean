import ZHarmonic
import ZMass
import ZEstimate
import ZSmall
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


variable {p q : ℕ}
attribute [local irreducible] zObs zNull nScore zH

/-- After separating the possible divisors, four rectangular ranges suffice. -/
theorem zRect (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (big : 11 ≤ q) :
    zNull (2*(p*q)) (Study03.unit3 p) 1 < 8 := by
  have hn : 4 ≤ 2*(p*q) := by have := Nat.le_mul_of_pos_right p hq.pos; omega
  have qr : (11:ℝ) ≤ q := by exact_mod_cast big
  have mass := zMass hp hq pg le
  rcases lt_or_ge p 11 with lo|hi
  · have cases : p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> first | decide | (exfalso; revert hp; decide)
    rcases cases with rfl|rfl|rfl
    · apply zEstimate (t:=21/10) hn hp.pos
      · have a := (zHAnti (by decide : 2 ≤ 11) big).trans zH11
        have b := (zHAnti (by decide : 2 ≤ 22) (by omega : 22 ≤ 2*q)).trans zH22
        have c := (zHAnti (by decide : 2 ≤ 33) (by omega : 33 ≤ 3*q)).trans zH33
        have d := (zHAnti (by decide : 2 ≤ 66) (by omega : 66 ≤ 2*(3*q))).trans zH66
        change Study03.massV (2*(3*q)) ≤ zH 2 + zH 3 + zH 6 + zH q + zH (2*q) +
          zH (3*q) + zH (2*(3*q)) at mass
        linarith only [mass,zH2,zH3,zH6,a,b,c,d]
      · push_cast; linarith only [qr]
    · apply zEstimate (t:=18/10) hn hp.pos
      · have a := (zHAnti (by decide : 2 ≤ 11) big).trans zH11
        have b := (zHAnti (by decide : 2 ≤ 22) (by omega : 22 ≤ 2*q)).trans zH22
        have c := (zHAnti (by decide : 2 ≤ 55) (by omega : 55 ≤ 5*q)).trans zH55
        have d := (zHAnti (by decide : 2 ≤ 110) (by omega : 110 ≤ 2*(5*q))).trans zH110
        change Study03.massV (2*(5*q)) ≤ zH 2 + zH 5 + zH 10 + zH q + zH (2*q) +
          zH (5*q) + zH (2*(5*q)) at mass
        linarith only [mass,zH2,zH5,zH10,a,b,c,d]
      · push_cast; linarith only [qr]
    · apply zEstimate (t:=17/10) hn hp.pos
      · have a := (zHAnti (by decide : 2 ≤ 11) big).trans zH11
        have b := (zHAnti (by decide : 2 ≤ 22) (by omega : 22 ≤ 2*q)).trans zH22
        have c := (zHAnti (by decide : 2 ≤ 77) (by omega : 77 ≤ 7*q)).trans zH77
        have d := (zHAnti (by decide : 2 ≤ 154) (by omega : 154 ≤ 2*(7*q))).trans zH154
        change Study03.massV (2*(7*q)) ≤ zH 2 + zH 7 + zH 14 + zH q + zH (2*q) +
          zH (7*q) + zH (2*(7*q)) at mass
        linarith only [mass,zH2,zH7,zH14,a,b,c,d]
      · push_cast; linarith only [qr]
  rcases lt_or_ge q 13 with lo|large
  · have eq : q = 11 := by
      interval_cases q <;> first | decide | (exfalso; revert hq; decide)
    subst q
    have ep : p = 11 := by omega
    subst p
    apply zEstimate (t:=11/10) hn hp.pos
    · have m := zMassSquare hp pg
      change Study03.massV (2*(11*11)) ≤ zH 2 + zH 11 + zH 22 + zH 121 + zH 242 at m
      linarith only [m,zH2,zH11,zH22,zH121,zH242]
    · norm_num
  · apply zEstimate (t:=14/10) hn hp.pos
    · have i := (zHAnti (by decide : 2 ≤ 11) hi).trans zH11
      have j := (zHAnti (by decide : 2 ≤ 22) (by omega : 22 ≤ 2*p)).trans zH22
      have a := (zHAnti (by decide : 2 ≤ 13) large).trans zH13
      have b := (zHAnti (by decide : 2 ≤ 26) (by omega : 26 ≤ 2*q)).trans zH26
      have low : 143 ≤ p*q := Nat.mul_le_mul hi large
      have c := (zHAnti (by decide : 2 ≤ 143) low).trans zH143
      have d := (zHAnti (by decide : 2 ≤ 286) (by omega : 286 ≤ 2*(p*q))).trans zH286
      linarith only [mass,zH2,i,j,a,b,c,d]
    · have lower : (11:ℝ) ≤ p := by exact_mod_cast hi
      have rel : (p:ℝ) ≤ q := by exact_mod_cast le
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left rel (Nat.cast_nonneg p),
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11) lower 2]

/-- All pairs of odd primes, also allowing p=q. No compiled table. -/
theorem zEvery (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    nScore 1 (2*(p*q)) = Study03.ratio (2*(p*q)) ∧ 1 < Study03.ratio (2*(p*q)) ∧
    ∃ v, ZShape (2*(p*q)) 1 v ∧ ∀ a : ℝ, 1 ≤ a → (nScore a (2*(p*q)) = 1 ↔ a = v) := by
  have hn : 4 ≤ 2*(p*q) := by have := Nat.le_mul_of_pos_right p hq.pos; omega
  have init : zNull (2*(p*q)) (Study03.unit3 p) 1 < 8 := by
    rcases lt_or_ge q 11 with lo|hi
    · have small : q ≤ 7 := by
        have : 3 ≤ q := pg.trans le
        interval_cases q <;> first | decide | (exfalso; revert hq; decide)
      have := Nat.mul_le_mul (le.trans small) small
      exact zTiny hp hq pg le (by omega)
    · exact zRect hp hq pg le hi
  obtain ⟨v,hv⟩ := zByEight hp hq pg le init
  have h := nStudy03 hn
  exact ⟨h,(hv.2.2.1 _ le_rfl hv.1).trans_eq h,v,hv,zRootOnly hv⟩

#print axioms zRect
#print axioms zEvery
end Pairing.Work.Growth
