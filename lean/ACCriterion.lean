import ACPeak
import ACBoundary
import ACSquare
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

open Board
attribute [local irreducible] aaG acNum acDenom zAtom

/-- Check only observed breakpoints in the open support. -/
def acInterior (m : ℕ) : Prop :=
  ∀ x ∈ acObsSet m, (∃ a ∈ acObsSet m, a < x) →
    (∃ b ∈ acObsSet m, x < b) → 0 ≤ aaG m x

theorem acMiddle (h : AAFour m) :
    ∃ y ∈ acObsSet m, (∃ x ∈ acObsSet m, x < y) ∧ (∃ z ∈ acObsSet m, y < z) ∧
      aaG m y < 0 := by
  obtain ⟨a,b,c,d,e,_,bc,cd,_,_,pb,nc,pd,_⟩ := h
  obtain ⟨y,hy,by',yd,ny⟩ := acValley bc cd pb nc pd
  obtain ⟨x,hx,xb⟩ := (acInside pb).1
  obtain ⟨z,hz,dz⟩ := (acInside pd).2
  exact ⟨y,hy,⟨x,hx,xb.trans by'⟩,⟨z,hz,yd.trans dz⟩,ny⟩

theorem acNoFour (h : acInterior m) : ¬ AAFour m := by
  intro four
  obtain ⟨x,hx,l,r,neg⟩ := acMiddle four
  exact neg.not_ge (h x hx l r)

theorem acUnique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (check : acInterior (2*(p*q)-1)) :
    ∃! x : ℝ, 0 < x ∧ nScore x (2*(p*q)) = 1 :=
  abUniqueOfNoFour hp hq pg le (acNoFour check)

/-- Only two shuffled peaks and one observed trough need to be specified. -/
def acThree (m : ℕ) : Prop :=
  ∃ b ∈ acNullSet m, ∃ c ∈ acObsSet m, ∃ d ∈ acNullSet m,
    b < c ∧ c < d ∧ 0 < aaG m b ∧ aaG m c < 0 ∧ 0 < aaG m d

theorem acLocate (h : AAFour m) : acThree m := by
  obtain ⟨a,b,c,d,e,ab,bc,cd,de,na,pb,nc,pd,ne⟩ := h
  obtain ⟨y,hy,by',yd,ny⟩ := acValley bc cd pb nc pd
  obtain ⟨x,hx,_,xy,px⟩ := acPeak ab by' na pb ny
  obtain ⟨z,hz,yz,_,pz⟩ := acPeak yd de ny pd ne
  exact ⟨x,hx,y,hy,z,hz,xy,yz,px,ny,pz⟩

theorem acPattern {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    AAFour (2*(p*q)-1) ↔ acThree (2*(p*q)-1) := by
  refine ⟨acLocate, ?_⟩
  rintro ⟨x,_,y,_,z,_,xy,yz,px,ny,pz⟩
  obtain ⟨a,na,before⟩ := aaLeft hp hq pg le
  obtain ⟨b,nb,after⟩ := aaUpperEnd hp hq pg le
  exact ⟨a,x,y,z,b,lt_of_not_ge (fun e => px.not_ge (before x e)),xy,yz,
    lt_of_not_ge (fun e => pz.not_ge (after z e)),na,px,ny,pz,nb⟩

#print axioms acMiddle
#print axioms acNoFour
#print axioms acUnique
#print axioms acLocate
#print axioms acPattern
end Pairing.Work.Growth
