import AATurn
import AAFailure
import AACov
import AABracketFine
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

attribute [local irreducible] nScore aaG zGap aaCov aaObs aaNull
variable {m n p q : ℕ}

def AAFour (m : ℕ) : Prop :=
  ∃ a b c d e : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    aaG m a < 0 ∧ 0 < aaG m b ∧ aaG m c < 0 ∧ 0 < aaG m d ∧ aaG m e < 0

/-- Two ways the quadratic test could fail. The alternatives need not
be disjoint and are necessary obstructions, not a converse. -/
theorem aaObstruction (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (failure : ¬ ZOneCut (2*(p*q))) :
    aaCov (2*(p*q)-1) < 0 ∨ AAFour (2*(p*q)-1) := by
  rcases lt_or_ge (aaCov (2*(p*q)-1)) 0 with neg|nn
  · exact Or.inl neg
  right
  have hn : 4 ≤ 2*(p*q) := by have := Nat.le_mul_of_pos_right p hq.pos; omega
  obtain ⟨eq,pos,_⟩ := zEvery hp hq pg le
  obtain ⟨x,y,xy,rise,fall⟩ := aaGainLoss hn (pos.trans_eq eq.symm) failure
  obtain ⟨B,hB⟩ := aaCovTail hn
  have tail : ∃ r : ℝ, ∀ t, r ≤ t → 0 ≤ zGap (2*(p*q)) (-t) := by
    refine ⟨B,fun t ht => ?_⟩
    rw [hB t ht]
    exact mul_nonneg (by norm_num) nn
  obtain ⟨b,c,d,bc,cd,up,down,again⟩ :=
    aaTurns (aaGapSlope _) (aaInitial _ hn) tail x y xy rise fall
  obtain ⟨a,pa,early⟩ := aaLeft hp hq pg le
  obtain ⟨e,pe,late⟩ := aaUpperEnd hp hq pg le
  exact ⟨a,b,c,d,e,lt_of_not_ge (fun t => up.not_ge (early b t)),bc,cd,
    lt_of_not_ge (fun t => again.not_ge (late d t)),pa,up,down,again,pe⟩

theorem aaDouble (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {a b : ℝ} (ap : 0 < a) (ab : a < b)
    (ea : nScore a (2*(p*q)) = 1) (eb : nScore b (2*(p*q)) = 1) :
    a < 1 ∧ (aaCov (2*(p*q)-1) < 0 ∨ AAFour (2*(p*q)-1)) := by
  have o := zSecondRequiresFailure hp hq pg le ap ab ea eb
  exact ⟨o.1,aaObstruction hp hq pg le o.2⟩

theorem aaSufficient (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (nn : 0 ≤ aaCov (2*(p*q)-1)) (few : ¬ AAFour (2*(p*q)-1)) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 := by
  have cut : ZOneCut (2*(p*q)) := by
    by_contra no
    exact (aaObstruction hp hq pg le no).elim nn.not_gt few
  obtain ⟨v,h,eq,_,_,only⟩ := zPositive hp hq pg le cut
  exact ⟨v,⟨zero_lt_one.trans h,eq⟩,fun x r => (only x r.1).mp r.2⟩

theorem aaCov18 : 0 < aaCov 17 := by
  obtain ⟨B,hB⟩ := aaCovTail (by decide : 4 ≤ 18)
  let x := max B (Real.log 128)
  have q := aaAfter128 aaGrid x (le_max_right _ _)
  have eq : 68 * zGap 18 (-x) = aaDiff aaObs aaNull x := aaTable x
  rw [← eq,hB _ (le_max_left _ _)] at q
  change 0 < 68 * (2 * aaCov 17) at q
  linarith only [q]

theorem aaCertified18 :
    ∃ v : ℝ, 709/206 < v ∧ v < 857/249 ∧ (857/249:ℝ) - 709/206 = 1/51294 ∧
      nScore v 18 = 1 ∧
      (∀ x : ℝ, 0 < x → x < v → 1 < nScore x 18) ∧
      (∀ x : ℝ, v < x → nScore x 18 < 1) ∧
      (∀ x : ℝ, 0 < x → (nScore x 18 = 1 ↔ x = v)) ∧
      StrictAntiOn (fun x => nScore x 18) (Set.Ici v) := by
  obtain ⟨w,hw,_⟩ := aaNarrow18
  obtain ⟨v,hv,eq,lo,hi,only⟩ := aaEighteen
  obtain ⟨_,_,u,shape,one⟩ := zEvery (p:=3) (q:=3) (by decide) (by decide) le_rfl le_rfl
  have ew := (only w ((by norm_num : (0:ℝ) < 709/206).trans hw.1.1)).mp hw.2
  have eu := (one v hv.le).mp eq
  subst w
  subst u
  exact ⟨v,hw.1.1,hw.1.2,by norm_num,eq,lo,hi,only,shape.2.2.2.2⟩

#print axioms aaObstruction
#print axioms aaDouble
#print axioms aaSufficient
#print axioms aaCov18
#print axioms aaCertified18
end Pairing.Work.Growth
