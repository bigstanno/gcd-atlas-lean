import AXDispatch
import AXProducts
namespace Pairing.Work.Growth.AX
open Board
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000
attribute [local irreducible] nScore acLow acHigh

/-- 21 has two distinct prime factors, yet the original score stays strictly above one. -/
theorem all21 {a : ℝ} (ha : 0 < a) : 1 < nScore a 21 :=
  byProducts p36 p196 p441 p784 p1225 p1764 p3969 p4900 p7056 p11025 p15876 p19600 p28224 p44100 p53361 p63504 p74529 p99225 p112896 p127449 p159201 p176400 p213444 p254016 p298116 p396900 p480249 p509796 p636804 p670761 p705600 p853776 p1016064 p1147041 p1192464 p1334025 p1432809 p1587600 p1863225 p1920996 p2039184 p2547216 p2683044 p2822400 p3186225 p3415104 p3980025 p4588164 p4769856 p5336100 p5731236 p7452900 p8156736 p9018009 p10188864 p12744900 p13660416 p15421329 p15920100 p19079424 p19263321 p21344400 p21538881 p26904969 p29811600 p32626944 p40755456 p46009089 p50979600 p63680400 ha

theorem noTie21 : ¬ ∃ a : ℝ, 0 < a ∧ nScore a 21 = 1 := by
  rintro ⟨a,ha,e⟩
  exact (all21 ha).ne' e

theorem counterexample :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      (∀ a : ℝ, 0 < a → 1 < nScore a (p*q)) :=
  ⟨3,7,by decide,by decide,by decide,by decide,fun _ h => all21 h⟩

#print axioms all21
#print axioms noTie21
#print axioms counterexample
end Pairing.Work.Growth.AX

