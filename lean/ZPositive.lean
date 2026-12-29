import ZEvery
import ZHinge
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

attribute [local irreducible] zGap nScore
variable {p q n : ℕ}

/-- The finite, continuous, piecewise quadratic test. It is deliberately
separate from the assertion about exponential sums. -/
def ZOneCut (n : ℕ) : Prop :=
  ∃ c : ℝ, (∀ t, t ≤ c → 0 ≤ zGap n t) ∧ (∀ t, c ≤ t → zGap n t ≤ 0)

theorem zPositive (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (cut : ZOneCut (2*(p*q))) :
    ∃ v : ℝ, 1 < v ∧ nScore v (2*(p*q)) = 1 ∧
      (∀ x : ℝ, 0 < x → x < v → 1 < nScore x (2*(p*q))) ∧
      (∀ x : ℝ, v < x → nScore x (2*(p*q)) < 1) ∧
      (∀ x : ℝ, 0 < x → (nScore x (2*(p*q)) = 1 ↔ x = v)) := by
  have hn : 4 ≤ 2*(p*q) := by have := Nat.le_mul_of_pos_right p hq.pos; omega
  obtain ⟨c,l,r⟩ := cut
  obtain ⟨eq,pos,v,hv,only⟩ := zEvery hp hq pg le
  have early (x : ℝ) (xp : 0 < x) (lo : x ≤ 1) : 1 < nScore x (2*(p*q)) :=
    zGapEarlier hn xp lo l r (pos.trans_eq eq.symm)
  refine ⟨v,hv.1,hv.2.1,?_,hv.2.2.2.1,?_⟩
  · intro x xp lt
    rcases le_total x 1 with low|high
    · exact early x xp low
    · exact hv.2.2.1 x high lt
  · intro x xp
    rcases le_total x 1 with low|high
    · exact iff_of_false (early x xp low).ne' (low.trans_lt hv.1).ne
    · exact only x high

theorem zSecondRequiresFailure (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {a b : ℝ} (ap : 0 < a) (ab : a < b)
    (ar : nScore a (2*(p*q)) = 1) (br : nScore b (2*(p*q)) = 1) :
    a < 1 ∧ ¬ ZOneCut (2*(p*q)) := by
  constructor
  · obtain ⟨_,_,v,_,only⟩ := zEvery hp hq pg le
    by_contra! hi
    exact ab.ne (((only a hi).mp ar).trans ((only b (hi.trans ab.le)).mp br).symm)
  · intro cut
    obtain ⟨v,_,_,_,_,only⟩ := zPositive hp hq pg le cut
    exact ab.ne (((only a ap).mp ar).trans ((only b (ap.trans ab)).mp br).symm)

#print axioms zPositive
#print axioms zSecondRequiresFailure
end Pairing.Work.Growth
