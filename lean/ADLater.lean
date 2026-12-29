import ADBand
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 1800000
variable {p q m : ℕ}
attribute [local irreducible] aaG acNum acDenom

/-- The two remaining witnesses are an observed negative square and a later
positive shuffled denominator. -/
def adRemaining (p q : ℕ) : Prop :=
  let m := 2*(p*q)-1
  ∃ y ∈ acXs m, ∃ z ∈ acYs m, (4*p)^2 < y ∧ y < z ∧
    acNum m y < acDenom m y ∧ acDenom m z < acNum m z

instance (p q : ℕ) : Decidable (adRemaining p q) := by
  unfold adRemaining
  infer_instance

private theorem adLogOrd {i j : ℕ} (pi : 0 < i) (pj : 0 < j) :
    Real.log i < Real.log j ↔ i < j := by
  rw [Real.log_lt_log_iff (Nat.cast_pos.mpr pi) (Nat.cast_pos.mpr pj), Nat.cast_lt]

theorem adLateIff (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    AAFour (2*(p*q)-1) ↔ adRemaining p q := by
  let m := 2*(p*q)-1
  have big := Nat.mul_le_mul pg (pg.trans le)
  have hm : 2 ≤ m := by unfold m; omega
  have ord := adOrder hp hq pg le
  have bx := ord.2.1
  have bd := (adBounds pg le).2
  rw [acPattern hp hq pg le]
  constructor
  · rintro ⟨x,_,v,hv,w,hw,xv,vw,px,nv,pw⟩
    obtain ⟨a,ha,ax'⟩ := (acInside px).1
    obtain ⟨d,hd,rfl⟩ := acFromX.mp ha
    obtain ⟨y,hy,rfl⟩ := acFromX.mp hv
    obtain ⟨z,hz,rfl⟩ := acFromY.mp hw
    have yp := acXsPos hy
    have zp := acYsPos hz
    have dy := (adLogOrd (acXsPos hd) yp).mp (ax'.trans xv)
    have lb : (adNext p q)^2 ≤ y := by
      rcases ord.2.2.2.1 y hy with e|h
      · rcases ord.2.2.2.1 d hd with f|g
        · omega
        · have := ord.2.2.1
          omega
      · exact h
    refine ⟨y,hy,z,hz,?_,(adLogOrd yp zp).mp vw,
      (acNeg hm yp).mp nv,(acPos hm zp).mp pw⟩
    by_contra! ub
    have mp : 0 < min (adNext p q) (3*p) := by have := (adBounds pg le).1; omega
    apply nv.not_ge
    apply le_of_lt
    apply adBand hp hq pg le
    · apply Real.log_le_log (by positivity)
      exact_mod_cast (Nat.pow_le_pow_left (min_le_left (adNext p q) (3*p)) 2).trans lb
    · apply Real.log_le_log (by positivity)
      exact_mod_cast ub
  · rintro ⟨y,hy,z,hz,ly,yz,ny,pz⟩
    have bp := acXsPos bx
    have yp := acXsPos hy
    have zp := acYsPos hz
    exact ⟨_,acObsSubsetNull m (acFromX.mpr ⟨_,bx,rfl⟩),
      _,acFromX.mpr ⟨y,hy,rfl⟩,_,acFromY.mpr ⟨z,hz,rfl⟩,
      (adLogOrd bp yp).mpr ((Nat.pow_le_pow_left bd 2).trans_lt ly),
      (adLogOrd yp zp).mpr yz,(adSecond hp hq pg le).2.2,
      (acNeg hm yp).mpr ny,(acPos hm zp).mpr pz⟩

theorem adNeedsLate (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {a b : ℝ} (ap : 0 < a) (lt : a < b)
    (ea : nScore a (2*(p*q)) = 1) (eb : nScore b (2*(p*q)) = 1) :
    a < 1 ∧ adRemaining p q := by
  obtain ⟨early,four⟩ := abNeedsFour hp hq pg le ap lt ea eb
  exact ⟨early,(adLateIff hp hq pg le).mp four⟩

theorem adUnique (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (clean : ¬ adRemaining p q) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 :=
  abUniqueOfNoFour hp hq pg le (fun h => clean ((adLateIff hp hq pg le).mp h))

#print axioms adLateIff
#print axioms adNeedsLate
#print axioms adUnique
end Pairing.Work.Growth
