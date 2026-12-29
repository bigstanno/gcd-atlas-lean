import ALSmall
import ALGrid66b0
import ALGrid66b1
import ALGrid66b2
import ALGrid66b3
import ALGrid66b4
import ALGrid66b5
import ALGrid66b6
import ALGrid66b7
import ALGrid42b0
import ALGrid42b1
import ALGrid42b2
import ALGrid42b3
import ALGrid42b4
import ALGrid42b5
import ALGrid42b6
import ALGrid42b7
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 4200000
attribute [local irreducible] ahDom nScore alRow

theorem alRows66 (i : ℕ) (hi : i < 64) : alRow 66 11 i := by
  interval_cases i
  · exact al66b0r0
  · exact al66b0r1
  · exact al66b0r2
  · exact al66b0r3
  · exact al66b0r4
  · exact al66b0r5
  · exact al66b0r6
  · exact al66b0r7
  · exact al66b1r8
  · exact al66b1r9
  · exact al66b1r10
  · exact al66b1r11
  · exact al66b1r12
  · exact al66b1r13
  · exact al66b1r14
  · exact al66b1r15
  · exact al66b2r16
  · exact al66b2r17
  · exact al66b2r18
  · exact al66b2r19
  · exact al66b2r20
  · exact al66b2r21
  · exact al66b2r22
  · exact al66b2r23
  · exact al66b3r24
  · exact al66b3r25
  · exact al66b3r26
  · exact al66b3r27
  · exact al66b3r28
  · exact al66b3r29
  · exact al66b3r30
  · exact al66b3r31
  · exact al66b4r32
  · exact al66b4r33
  · exact al66b4r34
  · exact al66b4r35
  · exact al66b4r36
  · exact al66b4r37
  · exact al66b4r38
  · exact al66b4r39
  · exact al66b5r40
  · exact al66b5r41
  · exact al66b5r42
  · exact al66b5r43
  · exact al66b5r44
  · exact al66b5r45
  · exact al66b5r46
  · exact al66b5r47
  · exact al66b6r48
  · exact al66b6r49
  · exact al66b6r50
  · exact al66b6r51
  · exact al66b6r52
  · exact al66b6r53
  · exact al66b6r54
  · exact al66b6r55
  · exact al66b7r56
  · exact al66b7r57
  · exact al66b7r58
  · exact al66b7r59
  · exact al66b7r60
  · exact al66b7r61
  · exact al66b7r62
  · exact al66b7r63

theorem alDuo66 {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) : ahDom 66 a {1,11} :=
  alAll (by decide) (by decide) (by decide) alRows66 lo up

theorem alUnique66 : ∃! a : ℝ, 0 < a ∧ nScore a 66 = 1 :=
  alFromDuo (p:=3) (q:=11) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => alDuo66 l u)

#print axioms alDuo66
#print axioms alUnique66
theorem alRows42 (i : ℕ) (hi : i < 64) : alRow 42 7 i := by
  interval_cases i
  · exact al42b0r0
  · exact al42b0r1
  · exact al42b0r2
  · exact al42b0r3
  · exact al42b0r4
  · exact al42b0r5
  · exact al42b0r6
  · exact al42b0r7
  · exact al42b1r8
  · exact al42b1r9
  · exact al42b1r10
  · exact al42b1r11
  · exact al42b1r12
  · exact al42b1r13
  · exact al42b1r14
  · exact al42b1r15
  · exact al42b2r16
  · exact al42b2r17
  · exact al42b2r18
  · exact al42b2r19
  · exact al42b2r20
  · exact al42b2r21
  · exact al42b2r22
  · exact al42b2r23
  · exact al42b3r24
  · exact al42b3r25
  · exact al42b3r26
  · exact al42b3r27
  · exact al42b3r28
  · exact al42b3r29
  · exact al42b3r30
  · exact al42b3r31
  · exact al42b4r32
  · exact al42b4r33
  · exact al42b4r34
  · exact al42b4r35
  · exact al42b4r36
  · exact al42b4r37
  · exact al42b4r38
  · exact al42b4r39
  · exact al42b5r40
  · exact al42b5r41
  · exact al42b5r42
  · exact al42b5r43
  · exact al42b5r44
  · exact al42b5r45
  · exact al42b5r46
  · exact al42b5r47
  · exact al42b6r48
  · exact al42b6r49
  · exact al42b6r50
  · exact al42b6r51
  · exact al42b6r52
  · exact al42b6r53
  · exact al42b6r54
  · exact al42b6r55
  · exact al42b7r56
  · exact al42b7r57
  · exact al42b7r58
  · exact al42b7r59
  · exact al42b7r60
  · exact al42b7r61
  · exact al42b7r62
  · exact al42b7r63

theorem alDuo42 {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) : ahDom 42 a {1,7} :=
  alAll (by decide) (by decide) (by decide) alRows42 lo up

theorem alUnique42 : ∃! a : ℝ, 0 < a ∧ nScore a 42 = 1 :=
  alFromDuo (p:=3) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => alDuo42 l u)

#print axioms alDuo42
#print axioms alUnique42

theorem alUpTo70 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (small : 2*(p*q) ≤ 70) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 :=
  alSmallOf alUnique42 alUnique66 hp hq pg le small

theorem alFiniteIff :
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q →
      ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) ↔
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → 70 < 2*(p*q) →
      2*(p*q) < 10^15 → ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1) := by
  constructor
  · exact fun h p q hp hq pg le _ _ => h p q hp hq pg le
  · intro h p q hp hq pg le
    rcases le_or_gt (2*(p*q)) 70 with tiny | mid
    · exact alUpTo70 hp hq pg le tiny
    rcases lt_or_ge (2*(p*q)) (10^15) with sm | big
    · exact h p q hp hq pg le mid sm
    · exact alhUnique hp hq pg le big

#print axioms alUpTo70
#print axioms alFiniteIff
end Pairing.Work.Growth
