import Spec
import AYSeven
import AYDirect4
import AYDirect5
import AYDirect8
import AYDirect9
import AYDirect11
import AYDirect13

namespace Pairing.Work.Growth.Dichotomy
open Board
attribute [local irreducible] nScore
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem through13 {n : ℕ} (hn : 4 ≤ n) (hu : n ≤ 13) (hp : IsPersistent n)
    {a : ℝ} (ha : 0 < a) : 1 < nScore a n := by
  have t : n=4 ∨ n=5 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=11 ∨ n=13 := by
    rcases hp with ⟨_,h4,h3⟩ | ⟨ho,_⟩ <;> omega
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Direct4.score4 ha
  · exact Direct5.score5 ha
  · exact Seven.scoreSeven ha
  · exact Direct8.score8 ha
  · exact Direct9.score9 ha
  · exact Direct11.score11 ha
  · exact Direct13.score13 ha

#print axioms through13
end Pairing.Work.Growth.Dichotomy
