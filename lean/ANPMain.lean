import ANFMain
import ANExtend
import ANPGrid98b0
import ANPGrid98b1
import ANPGrid98b2
import ANPGrid98b3
import ANPGrid98b4
import ANPGrid98b5
import ANPGrid98b6
import ANPGrid98b7
import ANPGrid102b0
import ANPGrid102b1
import ANPGrid102b2
import ANPGrid102b3
import ANPGrid102b4
import ANPGrid102b5
import ANPGrid102b6
import ANPGrid102b7
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 4200000
attribute [local irreducible] ahDom nScore anRow

theorem anpRows98 (i : ℕ) (hi : i < 64) : anRow 98 7 i anpR98 := by
  interval_cases i
  · exact anp98b0r0
  · exact anp98b0r1
  · exact anp98b0r2
  · exact anp98b0r3
  · exact anp98b0r4
  · exact anp98b0r5
  · exact anp98b0r6
  · exact anp98b0r7
  · exact anp98b1r8
  · exact anp98b1r9
  · exact anp98b1r10
  · exact anp98b1r11
  · exact anp98b1r12
  · exact anp98b1r13
  · exact anp98b1r14
  · exact anp98b1r15
  · exact anp98b2r16
  · exact anp98b2r17
  · exact anp98b2r18
  · exact anp98b2r19
  · exact anp98b2r20
  · exact anp98b2r21
  · exact anp98b2r22
  · exact anp98b2r23
  · exact anp98b3r24
  · exact anp98b3r25
  · exact anp98b3r26
  · exact anp98b3r27
  · exact anp98b3r28
  · exact anp98b3r29
  · exact anp98b3r30
  · exact anp98b3r31
  · exact anp98b4r32
  · exact anp98b4r33
  · exact anp98b4r34
  · exact anp98b4r35
  · exact anp98b4r36
  · exact anp98b4r37
  · exact anp98b4r38
  · exact anp98b4r39
  · exact anp98b5r40
  · exact anp98b5r41
  · exact anp98b5r42
  · exact anp98b5r43
  · exact anp98b5r44
  · exact anp98b5r45
  · exact anp98b5r46
  · exact anp98b5r47
  · exact anp98b6r48
  · exact anp98b6r49
  · exact anp98b6r50
  · exact anp98b6r51
  · exact anp98b6r52
  · exact anp98b6r53
  · exact anp98b6r54
  · exact anp98b6r55
  · exact anp98b7r56
  · exact anp98b7r57
  · exact anp98b7r58
  · exact anp98b7r59
  · exact anp98b7r60
  · exact anp98b7r61
  · exact anp98b7r62
  · exact anp98b7r63

theorem anpDuo98 {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) : ahDom 98 a {1,7} :=
  anAll (by decide) (by decide) (by decide) anpGood98 anpRows98 lo up

theorem anpUnique98 : ∃! a : ℝ, 0 < a ∧ nScore a 98 = 1 :=
  alFromDuo (p:=7) (q:=7) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => anpDuo98 l u)

#print axioms anpDuo98
#print axioms anpUnique98

theorem anpRows102 (i : ℕ) (hi : i < 64) : anRow 102 17 i anpR102 := by
  interval_cases i
  · exact anp102b0r0
  · exact anp102b0r1
  · exact anp102b0r2
  · exact anp102b0r3
  · exact anp102b0r4
  · exact anp102b0r5
  · exact anp102b0r6
  · exact anp102b0r7
  · exact anp102b1r8
  · exact anp102b1r9
  · exact anp102b1r10
  · exact anp102b1r11
  · exact anp102b1r12
  · exact anp102b1r13
  · exact anp102b1r14
  · exact anp102b1r15
  · exact anp102b2r16
  · exact anp102b2r17
  · exact anp102b2r18
  · exact anp102b2r19
  · exact anp102b2r20
  · exact anp102b2r21
  · exact anp102b2r22
  · exact anp102b2r23
  · exact anp102b3r24
  · exact anp102b3r25
  · exact anp102b3r26
  · exact anp102b3r27
  · exact anp102b3r28
  · exact anp102b3r29
  · exact anp102b3r30
  · exact anp102b3r31
  · exact anp102b4r32
  · exact anp102b4r33
  · exact anp102b4r34
  · exact anp102b4r35
  · exact anp102b4r36
  · exact anp102b4r37
  · exact anp102b4r38
  · exact anp102b4r39
  · exact anp102b5r40
  · exact anp102b5r41
  · exact anp102b5r42
  · exact anp102b5r43
  · exact anp102b5r44
  · exact anp102b5r45
  · exact anp102b5r46
  · exact anp102b5r47
  · exact anp102b6r48
  · exact anp102b6r49
  · exact anp102b6r50
  · exact anp102b6r51
  · exact anp102b6r52
  · exact anp102b6r53
  · exact anp102b6r54
  · exact anp102b6r55
  · exact anp102b7r56
  · exact anp102b7r57
  · exact anp102b7r58
  · exact anp102b7r59
  · exact anp102b7r60
  · exact anp102b7r61
  · exact anp102b7r62
  · exact anp102b7r63

theorem anpDuo102 {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) : ahDom 102 a {1,17} :=
  anAll (by decide) (by decide) (by decide) anpGood102 anpRows102 lo up

theorem anpUnique102 : ∃! a : ℝ, 0 < a ∧ nScore a 102 = 1 :=
  alFromDuo (p:=3) (q:=17) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => anpDuo102 l u)

#print axioms anpDuo102
#print axioms anpUnique102

theorem anpNext102 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (lo : 78 < 2*(p*q)) (up : 2*(p*q) ≤ 102) :
    2*(p*q) = 98 ∨ 2*(p*q) = 102 := by
  have check : ∀ i j : Fin 18, i.val.Prime → j.val.Prime → 3 ≤ i.val → i.val ≤ j.val →
      78 < 2*(i.val*j.val) → 2*(i.val*j.val) ≤ 102 →
        2*(i.val*j.val) = 98 ∨ 2*(i.val*j.val) = 102 := by
    decide +kernel
  have := Nat.mul_le_mul_right q pg
  exact check ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq pg le lo up

theorem anpUpTo102 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (small : 2*(p*q) ≤ 102) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  rcases le_or_gt (2*(p*q)) 78 with tiny | g
  · exact anfUpTo78 hp hq pg le tiny
  rcases anpNext102 hp hq pg le g small with h | h
  · rw [h]
    exact anpUnique98
  · rw [h]
    exact anpUnique102

#print axioms anpNext102
#print axioms anpUpTo102
end Pairing.Work.Growth
