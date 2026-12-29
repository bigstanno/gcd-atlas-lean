import ADLower
import ADWitness
import ADNormalize
namespace Pairing.Work.Growth
variable {p q : ℕ}

theorem adBounds (pg : 3 ≤ p) (le : p ≤ q) :
    2*p < adNext p q ∧ adNext p q ≤ 4*p := by
  unfold adNext
  split_ifs <;> omega

theorem adOrder (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    acFirstTwo (2*(p*q)-1) ((2*p)^2) ((adNext p q)^2) := by
  obtain ⟨a,b,c,d,e,⟨z,hz,zb⟩⟩ := adWitness hp hq pg le
  obtain ⟨low,up⟩ := adBounds pg le
  refine ⟨a,?_,Nat.pow_lt_pow_left low (by decide),?_,
    z,hz,lt_of_le_of_lt (Nat.pow_le_pow_left up 2) zb⟩
  · unfold adNext
    split_ifs with h k k
    · exact e h k
    · rcases le_total (2*q) 12 with t|t
      · rwa [min_eq_left t]
      · rw [min_eq_right t]
        exact d h
    · exact c (by omega)
    · rcases le_total (2*q) (3*p) with t|t
      · rwa [min_eq_left t]
      · rw [min_eq_right t]
        exact c (by omega)
  · intro v hv
    have hn := Nat.mul_le_mul pg (pg.trans le)
    have vp := acXsPos hv
    obtain ⟨r,i,j,k,rfl,hi,ij,jk,kn,ir,jr,kr⟩ :=
      adNormalize (n:=2*(p*q)) (by omega) hv
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at vp)
    rcases adLower hp hq pg le hr hi ij jk kn ir jr kr with eq|ineq
    · exact Or.inl (by rw [eq])
    · exact Or.inr (Nat.pow_le_pow_left ineq 2)

#print axioms adBounds
#print axioms adOrder
end Pairing.Work.Growth
