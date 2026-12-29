import ZCutTable

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3800000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096

/-- One copy of each unordered pair of old vertex labels. -/
def aaPairs : List (Fin 17 × Fin 17) :=
  (List.finRange 17).flatMap fun i =>
    ((List.finRange 17).filter fun j => decide (j < i)).map fun j => (i,j)

/-- Denominator of an exponent-one edge in the shifted index convention. -/
def aaDen (i j : ℕ) : ℕ := (i+1)*(j+1) / (Nat.gcd (i+1) (j+1))^2

def aaEdge (e : Fin 17 × Fin 17) := aaDen e.1 e.2
def aaLeg (e : Fin 17 × Fin 17) := aaDen e.1 17 * aaDen e.2 17

def aaEdges : List ℕ := aaPairs.map aaEdge
def aaLegs : List ℕ := aaPairs.map aaLeg

def aaObs : List ℕ := aaPairs.map fun e => aaEdge e * aaLeg e
def aaNull : List ℕ := aaEdges.flatMap fun a => aaLegs.map fun b => a*b


private theorem aaDenDvd (i j : ℕ) : (Nat.gcd (i+1) (j+1))^2 ∣ (i+1)*(j+1) := by
  rw [sq]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem aaDenPos (i j : ℕ) : 0 < aaDen i j := by
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  exact Nat.div_pos (Nat.le_of_dvd (by positivity) (aaDenDvd i j)) (by positivity)

private theorem aaKernel (i j : ℕ) :
    Arrival.kernel 1 i j = (aaDen i j : ℝ)⁻¹ := by
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel (aaDenDvd i j)
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]

private theorem aaEdgePos (e : Fin 17 × Fin 17) : 0 < aaEdge e := aaDenPos _ _
private theorem aaLegPos (e : Fin 17 × Fin 17) : 0 < aaLeg e :=
  Nat.mul_pos (aaDenPos _ _) (aaDenPos _ _)

private theorem aaCount : aaPairs.length = 136 := by decide +kernel

theorem aaLengths : aaObs.length = 136 ∧ aaNull.length = 18496 := by decide +kernel

theorem aaPos : (∀ d ∈ aaObs, 0 < d) ∧ (∀ d ∈ aaNull, 0 < d) := by
  constructor
  · intro d hd
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hd
    exact Nat.mul_pos (aaEdgePos e) (aaLegPos e)
  · intro d hd
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hd
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
    exact Nat.mul_pos (aaEdgePos e) (aaLegPos f)

private theorem aaFlatSum {α β : Type} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

private theorem aaConst (c : ℝ) : (aaPairs.map fun _ => c).sum = 136*c := by
  have eq (l : List (Fin 17 × Fin 17)) : (l.map fun _ => c).sum = (l.length:ℝ)*c := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_succ]
      ring
  rw [eq,aaCount]
  norm_num

/-- The first log moments cancel by equality of the two marginal laws. -/
theorem aaLogBalance :
    136 * (aaObs.map fun d : ℕ => Real.log (d:ℝ)).sum =
      (aaNull.map fun d : ℕ => Real.log (d:ℝ)).sum := by
  have add (e f : Fin 17 × Fin 17) :
      Real.log (↑(aaEdge e * aaLeg f : ℕ) : ℝ) =
      Real.log (aaEdge e : ℝ) + Real.log (aaLeg f : ℝ) := by
    have ep := aaEdgePos e
    have lp := aaLegPos f
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  rw [aaObs,aaNull,aaEdges,aaLegs,List.flatMap_map,aaFlatSum]
  simp only [List.map_map,Function.comp_def,add,List.sum_map_add,aaConst,List.sum_map_mul_left]
  ring

private theorem aaPairSum (f : Fin 17 × Fin 17 → ℝ) :
    (aaPairs.map f).sum = zCutLower (m:=17) (fun i j => f (i,j)) := by
  have all : (List.finRange 17).toFinset = univ := by ext i; simp
  rw [aaPairs,aaFlatSum,← List.sum_toFinset _ (List.nodup_finRange _),all,zCutLower]
  refine sum_congr rfl fun i _ => ?_
  have sub : ((List.finRange 17).filter fun j => decide (j < i)).toFinset =
      univ.filter (fun j => j < i) := by ext j; simp
  rw [List.map_map,← List.sum_toFinset _ ((List.nodup_finRange 17).filter _),sub,sum_filter]
  rfl

private theorem aaCut (x : ℝ) (i j k l : Fin 17) :
    (max (x - Real.log (↑(aaEdge (i,j) * aaLeg (k,l) : ℕ) : ℝ)) 0)^2 =
      zCutCell (-x) i j k l := by
  unfold aaEdge aaLeg zCutCell
  simp only [Nat.cast_mul,aaKernel,← mul_inv,Real.log_inv,sub_neg_eq_add]
  rw [sub_eq_add_neg,add_comm x]

private theorem aaObsCut (x : ℝ) :
    (aaObs.map fun d : ℕ => (max (x - Real.log (d:ℝ)) 0)^2).sum =
      zCutLower (m:=17) (fun i j => zCutCell (-x) i j i j) := by
  rw [aaObs,List.map_map,aaPairSum]
  simp only [Function.comp_def,aaCut]

private theorem aaNullCut (x : ℝ) :
    (aaNull.map fun d : ℕ => (max (x - Real.log (d:ℝ)) 0)^2).sum =
      zCutLower (m:=17) (fun i j => zCutLower (zCutCell (-x) i j)) := by
  rw [aaNull,aaEdges,aaLegs,List.flatMap_map,aaFlatSum]
  simp only [List.map_map,Function.comp_def,aaPairSum,aaCut]

/-- Exact integer normalization of the hinge table at n=18.
    The ordered-pair total has 272 terms and the unordered table has 136. -/
theorem aaTable (x : ℝ) :
    68 * zGap 18 (-x) =
      136 * (aaObs.map fun d : ℕ => (max (x - Real.log (d:ℝ)) 0)^2).sum -
        (aaNull.map fun d : ℕ => (max (x - Real.log (d:ℝ)) 0)^2).sum := by
  rw [aaObsCut,aaNullCut]
  have h := zCutUnordered (n:=18) (by decide) (-x)
  change zGap 18 (-x) / (2*((17:ℝ)*(17-1))) =
    zCutLower (m:=17) (fun i j => zCutCell (-x) i j i j) / (2*((17:ℝ)*(17-1)/2)) -
    zCutLower (m:=17) (fun i j => zCutLower (zCutCell (-x) i j)) /
      (2*((17:ℝ)*(17-1)/2)^2) at h
  linarith only [h]

#print axioms aaTable
#print axioms aaLogBalance
#print axioms aaLengths
#print axioms aaPos
end Pairing.Work.Growth
