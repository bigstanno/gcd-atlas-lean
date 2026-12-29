import ALXMain
import ANFGrid78b0
import ANFGrid78b1
import ANFGrid78b2
import ANFGrid78b3
import ANFGrid78b4
import ANFGrid78b5
import ANFGrid78b6
import ANFGrid78b7
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 4200000
attribute [local irreducible] ahDom nScore alRow

theorem anfRows78 (i : ℕ) (hi : i < 64) : alRow 78 13 i := by
  interval_cases i
  · exact anf78b0r0
  · exact anf78b0r1
  · exact anf78b0r2
  · exact anf78b0r3
  · exact anf78b0r4
  · exact anf78b0r5
  · exact anf78b0r6
  · exact anf78b0r7
  · exact anf78b1r8
  · exact anf78b1r9
  · exact anf78b1r10
  · exact anf78b1r11
  · exact anf78b1r12
  · exact anf78b1r13
  · exact anf78b1r14
  · exact anf78b1r15
  · exact anf78b2r16
  · exact anf78b2r17
  · exact anf78b2r18
  · exact anf78b2r19
  · exact anf78b2r20
  · exact anf78b2r21
  · exact anf78b2r22
  · exact anf78b2r23
  · exact anf78b3r24
  · exact anf78b3r25
  · exact anf78b3r26
  · exact anf78b3r27
  · exact anf78b3r28
  · exact anf78b3r29
  · exact anf78b3r30
  · exact anf78b3r31
  · exact anf78b4r32
  · exact anf78b4r33
  · exact anf78b4r34
  · exact anf78b4r35
  · exact anf78b4r36
  · exact anf78b4r37
  · exact anf78b4r38
  · exact anf78b4r39
  · exact anf78b5r40
  · exact anf78b5r41
  · exact anf78b5r42
  · exact anf78b5r43
  · exact anf78b5r44
  · exact anf78b5r45
  · exact anf78b5r46
  · exact anf78b5r47
  · exact anf78b6r48
  · exact anf78b6r49
  · exact anf78b6r50
  · exact anf78b6r51
  · exact anf78b6r52
  · exact anf78b6r53
  · exact anf78b6r54
  · exact anf78b6r55
  · exact anf78b7r56
  · exact anf78b7r57
  · exact anf78b7r58
  · exact anf78b7r59
  · exact anf78b7r60
  · exact anf78b7r61
  · exact anf78b7r62
  · exact anf78b7r63

theorem anfDuo78 {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) : ahDom 78 a {1,13} :=
  alAll (by decide) (by decide) (by decide) anfRows78 lo up

theorem anfUnique78 : ∃! a : ℝ, 0 < a ∧ nScore a 78 = 1 :=
  alFromDuo (p:=3) (q:=13) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => anfDuo78 l u)

theorem anfNext78 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (lo : 70 < 2*(p*q)) (up : 2*(p*q) ≤ 78) :
    2*(p*q) = 78 := by
  have check : ∀ i j : Fin 14, i.val.Prime → j.val.Prime → 3 ≤ i.val → i.val ≤ j.val →
      70 < 2*(i.val*j.val) → 2*(i.val*j.val) ≤ 78 → 2*(i.val*j.val) = 78 := by
    decide +kernel
  have := Nat.mul_le_mul_right q pg
  exact check ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq pg le lo up

theorem anfUpTo78 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (small : 2*(p*q) ≤ 78) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  rcases le_or_gt (2*(p*q)) 70 with tiny | g
  · exact alUpTo70 hp hq pg le tiny
  rw [anfNext78 hp hq pg le g small]
  exact anfUnique78

#print axioms anfDuo78
#print axioms anfUnique78
#print axioms anfNext78
#print axioms anfUpTo78
end Pairing.Work.Growth
