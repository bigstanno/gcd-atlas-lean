import ARPair
import ARMass
import ARTwin
import APCut
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
attribute [local irreducible] afPart ahV anScale anX anZ

theorem arWitness : afPart (3484798-1) (3/8) 2643 < 0 := by
  rw [anSign (n:=3484798) (by decide) (by decide) (by norm_num),
      show (3484798-1:ℕ)/2643=1318 by decide, show Nat.gcd 2643 3484798=1 by decide, anGain]
  apply sub_neg.mpr
  have nn : 0 ≤ anZ 3484798 1318 1 (3/8) :=
    by rw [anZ]; exact ahQNonneg (anLinePos 3484798 1 (3/8))
  refine lt_of_le_of_lt (mul_le_mul arScaleBound arZBound nn (by norm_num)) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul arVBound arXBound (by norm_num) (ahVPos (by decide) _))
  norm_num

/-- The set of attainable counts, with no bound on the graph size. -/
def arAttained (r : ℕ) : Prop := ∃ p q d : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧ 1 ≤ d ∧
    ∃ a : ℝ, 1/4 ≤ a ∧ a ≤ 3/8 ∧ afPart (2*(p*q)-1) a d ≤ 0 ∧ (2*(p*q)-1)/d = r

theorem arAttained1318 : arAttained 1318 :=
  ⟨1319,1321,2643,by decide +kernel,by decide +kernel,by decide,by decide,by decide,
    3/8,by norm_num,le_rfl,arWitness.le,by decide⟩

theorem arMaximum : ∃ R : ℕ, 1318 ≤ R ∧ R ≤ 23999 ∧ arAttained R ∧
    ∀ r : ℕ, arAttained r → r ≤ R := by
  classical
  let S := (range 24000).filter arAttained
  have iffS (r : ℕ) : r ∈ S ↔ arAttained r := by
    refine mem_filter.trans ⟨And.right, fun h => ⟨mem_range.mpr ?_, h⟩⟩
    obtain ⟨p,q,d,hp,hq,pg,le,hd,a,lo,hi,bad,rfl⟩ := h
    exact apShort hp hq pg le hd lo hi bad
  have h := (iffS 1318).mpr arAttained1318
  have ne : S.Nonempty := ⟨_,h⟩
  have mem := S.max'_mem ne
  have lt : S.max' ne < 24000 := mem_range.mp (mem_filter.mp mem).1
  exact ⟨S.max' ne, S.le_max' _ h, by omega, (iffS _).mp mem,
    fun r hr => S.le_max' _ ((iffS r).mpr hr)⟩

#print axioms arWitness
#print axioms arAttained1318
#print axioms arMaximum
end Pairing.Work.Growth
