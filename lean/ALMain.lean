import ALExtend
import ALGrid70b0
import ALGrid70b1
import ALGrid70b2
import ALGrid70b3
import ALGrid70b4
import ALGrid70b5
import ALGrid70b6
import ALGrid70b7
import ALGrid50b0
import ALGrid50b1
import ALGrid50b2
import ALGrid50b3
import ALGrid50b4
import ALGrid50b5
import ALGrid50b6
import ALGrid50b7
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3500000
attribute [local irreducible] ahDom nScore alRow

theorem alRows70 (i : ℕ) (hi : i < 64) : alRow 70 7 i := by
  interval_cases i
  · exact al70b0r0
  · exact al70b0r1
  · exact al70b0r2
  · exact al70b0r3
  · exact al70b0r4
  · exact al70b0r5
  · exact al70b0r6
  · exact al70b0r7
  · exact al70b1r8
  · exact al70b1r9
  · exact al70b1r10
  · exact al70b1r11
  · exact al70b1r12
  · exact al70b1r13
  · exact al70b1r14
  · exact al70b1r15
  · exact al70b2r16
  · exact al70b2r17
  · exact al70b2r18
  · exact al70b2r19
  · exact al70b2r20
  · exact al70b2r21
  · exact al70b2r22
  · exact al70b2r23
  · exact al70b3r24
  · exact al70b3r25
  · exact al70b3r26
  · exact al70b3r27
  · exact al70b3r28
  · exact al70b3r29
  · exact al70b3r30
  · exact al70b3r31
  · exact al70b4r32
  · exact al70b4r33
  · exact al70b4r34
  · exact al70b4r35
  · exact al70b4r36
  · exact al70b4r37
  · exact al70b4r38
  · exact al70b4r39
  · exact al70b5r40
  · exact al70b5r41
  · exact al70b5r42
  · exact al70b5r43
  · exact al70b5r44
  · exact al70b5r45
  · exact al70b5r46
  · exact al70b5r47
  · exact al70b6r48
  · exact al70b6r49
  · exact al70b6r50
  · exact al70b6r51
  · exact al70b6r52
  · exact al70b6r53
  · exact al70b6r54
  · exact al70b6r55
  · exact al70b7r56
  · exact al70b7r57
  · exact al70b7r58
  · exact al70b7r59
  · exact al70b7r60
  · exact al70b7r61
  · exact al70b7r62
  · exact al70b7r63

theorem alDuo70 {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) : ahDom 70 a {1,7} :=
  alAll (by decide) (by decide) (by decide) alRows70 lo up

theorem alUnique70 : ∃! a : ℝ, 0 < a ∧ nScore a 70 = 1 :=
  alFromDuo (p:=5) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => alDuo70 l u)

#print axioms alDuo70
#print axioms alUnique70

theorem alRows50 (i : ℕ) (hi : i < 64) : alRow 50 5 i := by
  interval_cases i
  · exact al50b0r0
  · exact al50b0r1
  · exact al50b0r2
  · exact al50b0r3
  · exact al50b0r4
  · exact al50b0r5
  · exact al50b0r6
  · exact al50b0r7
  · exact al50b1r8
  · exact al50b1r9
  · exact al50b1r10
  · exact al50b1r11
  · exact al50b1r12
  · exact al50b1r13
  · exact al50b1r14
  · exact al50b1r15
  · exact al50b2r16
  · exact al50b2r17
  · exact al50b2r18
  · exact al50b2r19
  · exact al50b2r20
  · exact al50b2r21
  · exact al50b2r22
  · exact al50b2r23
  · exact al50b3r24
  · exact al50b3r25
  · exact al50b3r26
  · exact al50b3r27
  · exact al50b3r28
  · exact al50b3r29
  · exact al50b3r30
  · exact al50b3r31
  · exact al50b4r32
  · exact al50b4r33
  · exact al50b4r34
  · exact al50b4r35
  · exact al50b4r36
  · exact al50b4r37
  · exact al50b4r38
  · exact al50b4r39
  · exact al50b5r40
  · exact al50b5r41
  · exact al50b5r42
  · exact al50b5r43
  · exact al50b5r44
  · exact al50b5r45
  · exact al50b5r46
  · exact al50b5r47
  · exact al50b6r48
  · exact al50b6r49
  · exact al50b6r50
  · exact al50b6r51
  · exact al50b6r52
  · exact al50b6r53
  · exact al50b6r54
  · exact al50b6r55
  · exact al50b7r56
  · exact al50b7r57
  · exact al50b7r58
  · exact al50b7r59
  · exact al50b7r60
  · exact al50b7r61
  · exact al50b7r62
  · exact al50b7r63

theorem alDuo50 {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) : ahDom 50 a {1,5} :=
  alAll (by decide) (by decide) (by decide) alRows50 lo up

theorem alUnique50 : ∃! a : ℝ, 0 < a ∧ nScore a 50 = 1 :=
  alFromDuo (p:=5) (q:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => alDuo50 l u)

#print axioms alDuo50
#print axioms alUnique50
end Pairing.Work.Growth
