import ANPMain
import ANExtend
import AOQGrid110b0
import AOQGrid110b1
import AOQGrid110b2
import AOQGrid110b3
import AOQGrid110b4
import AOQGrid110b5
import AOQGrid110b6
import AOQGrid110b7
import AOQGrid114b0
import AOQGrid114b1
import AOQGrid114b2
import AOQGrid114b3
import AOQGrid114b4
import AOQGrid114b5
import AOQGrid114b6
import AOQGrid114b7
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 4200000
attribute [local irreducible] ahDom nScore anRow

theorem aoqRows110 (i : ℕ) (hi : i < 64) : anRow 110 11 i aoqR110 := by
  interval_cases i
  · exact aoq110b0r0
  · exact aoq110b0r1
  · exact aoq110b0r2
  · exact aoq110b0r3
  · exact aoq110b0r4
  · exact aoq110b0r5
  · exact aoq110b0r6
  · exact aoq110b0r7
  · exact aoq110b1r8
  · exact aoq110b1r9
  · exact aoq110b1r10
  · exact aoq110b1r11
  · exact aoq110b1r12
  · exact aoq110b1r13
  · exact aoq110b1r14
  · exact aoq110b1r15
  · exact aoq110b2r16
  · exact aoq110b2r17
  · exact aoq110b2r18
  · exact aoq110b2r19
  · exact aoq110b2r20
  · exact aoq110b2r21
  · exact aoq110b2r22
  · exact aoq110b2r23
  · exact aoq110b3r24
  · exact aoq110b3r25
  · exact aoq110b3r26
  · exact aoq110b3r27
  · exact aoq110b3r28
  · exact aoq110b3r29
  · exact aoq110b3r30
  · exact aoq110b3r31
  · exact aoq110b4r32
  · exact aoq110b4r33
  · exact aoq110b4r34
  · exact aoq110b4r35
  · exact aoq110b4r36
  · exact aoq110b4r37
  · exact aoq110b4r38
  · exact aoq110b4r39
  · exact aoq110b5r40
  · exact aoq110b5r41
  · exact aoq110b5r42
  · exact aoq110b5r43
  · exact aoq110b5r44
  · exact aoq110b5r45
  · exact aoq110b5r46
  · exact aoq110b5r47
  · exact aoq110b6r48
  · exact aoq110b6r49
  · exact aoq110b6r50
  · exact aoq110b6r51
  · exact aoq110b6r52
  · exact aoq110b6r53
  · exact aoq110b6r54
  · exact aoq110b6r55
  · exact aoq110b7r56
  · exact aoq110b7r57
  · exact aoq110b7r58
  · exact aoq110b7r59
  · exact aoq110b7r60
  · exact aoq110b7r61
  · exact aoq110b7r62
  · exact aoq110b7r63

theorem aoqDuo110 {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) : ahDom 110 a {1,11} :=
  anAll (by decide) (by decide) (by decide) aoqGood110 aoqRows110 lo up

theorem aoqUnique110 : ∃! a : ℝ, 0 < a ∧ nScore a 110 = 1 :=
  alFromDuo (p:=5) (q:=11) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => aoqDuo110 l u)

#print axioms aoqDuo110
#print axioms aoqUnique110

theorem aoqRows114 (i : ℕ) (hi : i < 64) : anRow 114 19 i aoqR114 := by
  interval_cases i
  · exact aoq114b0r0
  · exact aoq114b0r1
  · exact aoq114b0r2
  · exact aoq114b0r3
  · exact aoq114b0r4
  · exact aoq114b0r5
  · exact aoq114b0r6
  · exact aoq114b0r7
  · exact aoq114b1r8
  · exact aoq114b1r9
  · exact aoq114b1r10
  · exact aoq114b1r11
  · exact aoq114b1r12
  · exact aoq114b1r13
  · exact aoq114b1r14
  · exact aoq114b1r15
  · exact aoq114b2r16
  · exact aoq114b2r17
  · exact aoq114b2r18
  · exact aoq114b2r19
  · exact aoq114b2r20
  · exact aoq114b2r21
  · exact aoq114b2r22
  · exact aoq114b2r23
  · exact aoq114b3r24
  · exact aoq114b3r25
  · exact aoq114b3r26
  · exact aoq114b3r27
  · exact aoq114b3r28
  · exact aoq114b3r29
  · exact aoq114b3r30
  · exact aoq114b3r31
  · exact aoq114b4r32
  · exact aoq114b4r33
  · exact aoq114b4r34
  · exact aoq114b4r35
  · exact aoq114b4r36
  · exact aoq114b4r37
  · exact aoq114b4r38
  · exact aoq114b4r39
  · exact aoq114b5r40
  · exact aoq114b5r41
  · exact aoq114b5r42
  · exact aoq114b5r43
  · exact aoq114b5r44
  · exact aoq114b5r45
  · exact aoq114b5r46
  · exact aoq114b5r47
  · exact aoq114b6r48
  · exact aoq114b6r49
  · exact aoq114b6r50
  · exact aoq114b6r51
  · exact aoq114b6r52
  · exact aoq114b6r53
  · exact aoq114b6r54
  · exact aoq114b6r55
  · exact aoq114b7r56
  · exact aoq114b7r57
  · exact aoq114b7r58
  · exact aoq114b7r59
  · exact aoq114b7r60
  · exact aoq114b7r61
  · exact aoq114b7r62
  · exact aoq114b7r63

theorem aoqDuo114 {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) : ahDom 114 a {1,19} :=
  anAll (by decide) (by decide) (by decide) aoqGood114 aoqRows114 lo up

theorem aoqUnique114 : ∃! a : ℝ, 0 < a ∧ nScore a 114 = 1 :=
  alFromDuo (p:=3) (q:=19) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ l u => aoqDuo114 l u)

#print axioms aoqDuo114
#print axioms aoqUnique114

theorem aoqNext114 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (lo : 102 < 2*(p*q)) (up : 2*(p*q) ≤ 114) :
    2*(p*q) = 110 ∨ 2*(p*q) = 114 := by
  have check : ∀ i j : Fin 20, i.val.Prime → j.val.Prime → 3 ≤ i.val → i.val ≤ j.val →
      102 < 2*(i.val*j.val) → 2*(i.val*j.val) ≤ 114 →
        2*(i.val*j.val) = 110 ∨ 2*(i.val*j.val) = 114 := by
    decide +kernel
  have := Nat.mul_le_mul_right q pg
  exact check ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq pg le lo up

theorem aoqUpTo114 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (small : 2*(p*q) ≤ 114) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  rcases le_or_gt (2*(p*q)) 102 with tiny | g
  · exact anpUpTo102 hp hq pg le tiny
  rcases aoqNext114 hp hq pg le g small with h | h
  · rw [h]
    exact aoqUnique110
  · rw [h]
    exact aoqUnique114

#print axioms aoqNext114
#print axioms aoqUpTo114
end Pairing.Work.Growth
