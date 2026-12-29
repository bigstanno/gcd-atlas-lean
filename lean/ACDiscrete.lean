import ACCriterion
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

attribute [local irreducible] aaG acNum acDenom zAtom
def acPairs (m : ℕ) :=
  (univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 ≠ ij.2)

def acXs (m : ℕ) := (acPairs m).image (fun ij => (acRoot m ij.1 ij.2)^2)
def acYs (m : ℕ) := ((acPairs m) ×ˢ (acPairs m)).image
    (fun ijkl => acDen m ijkl.1.1 ijkl.1.2 ijkl.2.1 ijkl.2.2)

theorem acXsPos {d : ℕ} (h : d ∈ acXs m) : 0 < d := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
  exact (acSquareExact m i j) ▸ acDenPos m i j i j

theorem acYsPos {d : ℕ} (h : d ∈ acYs m) : 0 < d := by
  obtain ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,_,rfl⟩ := mem_image.mp h
  exact acDenPos m i j k l

theorem acFromX {x : ℝ} : x ∈ acObsSet m ↔ ∃ d ∈ acXs m, x = Real.log d := by
  rw [acObsMem]
  constructor
  · rintro ⟨i,j,h,rfl⟩
    refine ⟨(acRoot m i j)^2, mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩,?_⟩
    rw [acAtomLog, ← acSquareExact]
    rfl
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hd
    refine ⟨i,j,(mem_filter.mp ij).2, ?_⟩
    rw [acAtomLog,← acSquareExact]
    rfl

theorem acFromY {x : ℝ} : x ∈ acNullSet m ↔ ∃ d ∈ acYs m, x = Real.log d := by
  rw [acNullMemPair]
  constructor
  · rintro ⟨i,j,k,l,ij,kl,rfl⟩
    exact ⟨_,mem_image.mpr ⟨((i,j),(k,l)),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ij⟩,mem_filter.mpr ⟨mem_univ _,kl⟩⟩,rfl⟩,acAtomPair i j k l⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,h,rfl⟩ := mem_image.mp hd
    obtain ⟨ij,kl⟩ := mem_product.mp h
    exact ⟨i,j,k,l,(mem_filter.mp ij).2,(mem_filter.mp kl).2,(acAtomPair i j k l).symm⟩

/-- A finite test involving integer arithmetic alone, with equality kept distinct. -/
def acWitness (m : ℕ) : Prop :=
  ∃ x ∈ acYs m, ∃ y ∈ acXs m, ∃ z ∈ acYs m, x < y ∧ y < z ∧
    acDenom m x < acNum m x ∧ acNum m y < acDenom m y ∧ acDenom m z < acNum m z

instance (m : ℕ) : Decidable (acWitness m) := by unfold acWitness; infer_instance

private theorem acLogLT {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a < Real.log b ↔ a < b := by
  rw [Real.log_lt_log_iff (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb), Nat.cast_lt]

theorem acInteger (hm : 2 ≤ m) : acThree m ↔ acWitness m := by
  constructor
  · rintro ⟨b,hb,c,hc,d,hd,bc,cd,pb,nc,pd⟩
    obtain ⟨x,hx,rfl⟩ := acFromY.mp hb
    obtain ⟨y,hy,rfl⟩ := acFromX.mp hc
    obtain ⟨z,hz,rfl⟩ := acFromY.mp hd
    have a := acYsPos hx
    have e := acXsPos hy
    have f := acYsPos hz
    exact ⟨x,hx,y,hy,z,hz,(acLogLT a e).mp bc,(acLogLT e f).mp cd,
      (acPos hm a).mp pb,(acNeg hm e).mp nc,(acPos hm f).mp pd⟩
  · rintro ⟨x,hx,y,hy,z,hz,xy,yz,px,ny,pz⟩
    have a := acYsPos hx
    have e := acXsPos hy
    have f := acYsPos hz
    exact ⟨_,acFromY.mpr ⟨x,hx,rfl⟩,_,acFromX.mpr ⟨y,hy,rfl⟩,_,acFromY.mpr ⟨z,hz,rfl⟩,
      (acLogLT a e).mpr xy,(acLogLT e f).mpr yz,
      (acPos hm a).mpr px,(acNeg hm e).mpr ny,(acPos hm f).mpr pz⟩

theorem acExact {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    AAFour (2*(p*q)-1) ↔ acWitness (2*(p*q)-1) := by
  have := Nat.mul_le_mul pg (pg.trans le)
  exact (acPattern hp hq pg le).trans (acInteger (by omega))

#print axioms acExact
end Pairing.Work.Growth
