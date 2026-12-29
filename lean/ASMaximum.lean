import ASWWitness
import ASDWide
noncomputable section
namespace Pairing.Work.Growth

theorem asMaximum : ∃ R : ℕ, 1320 ≤ R ∧ R ≤ 6648 ∧ arAttained R ∧
    ∀ r : ℕ, arAttained r → r ≤ R := by
  obtain ⟨R,_,_,w,top⟩ := arMaximum
  refine ⟨R,top _ aswAttained1320,?_,w,top⟩
  obtain ⟨p,q,d,hp,hq,pg,le,hd,a,lo,hi,bad,rfl⟩ := w
  exact Nat.le_of_lt_succ (asdShort hp hq pg le hd lo hi bad)

#print axioms asMaximum
end Pairing.Work.Growth
