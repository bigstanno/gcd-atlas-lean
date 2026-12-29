import AFThirtyPack
noncomputable section
namespace Pairing.Work.Growth
open Finset Equiv
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

abbrev AFPair := Fin 29 × Fin 29
def afP : List AFPair := (List.finRange 29).flatMap fun i =>
  ((List.finRange 29).filter fun j => decide (j ≠ i)).map fun j => (i,j)
def afE (e : AFPair) := aaDen e.1 e.2
def afL (e : AFPair) := aaDen e.1 29 * aaDen e.2 29
def afPairs := afP.flatMap fun a => afP.map fun b => (a,b)
def afO (e : AFPair) := afE e * afL e
def afN (e : AFPair × AFPair) := afE e.1 * afL e.2
theorem afLen : afP.length = 812 := by decide +kernel

theorem afFlat {α β γ : Type} [AddMonoid γ] (l : List α) (g : α → List β) (f : β → γ) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]
theorem afSum (f : AFPair → ℝ) :
    (afP.map f).sum = Study03.total (fun i j => f (i,j)) := by
  have all : (List.finRange 29).toFinset = univ := by ext i; simp
  rw [afP,afFlat,← List.sum_toFinset _ (List.nodup_finRange _),all,Study03.total]
  refine sum_congr rfl fun i _ => ?_
  have sub : ((List.finRange 29).filter fun j => decide (j ≠ i)).toFinset =
      univ.filter (fun j => j ≠ i) := by ext j; simp
  rw [List.map_map,← List.sum_toFinset _ ((List.nodup_finRange 29).filter _),sub,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i=j
  · subst j; simp [Study03.off]
  · simp [Study03.off,h,Ne.symm h]

def afH (r : Bool) (x : ℝ) (d : ℕ) := max (if r then Real.log d - x else x - Real.log d) 0
attribute [local irreducible] aaG afP afPairs
theorem afForward (x : ℝ) :
    aaG 29 x = (afP.map fun a => afH false x (afO a)).sum -
      (afPairs.map fun a => afH false x (afN a)).sum / 812 := by
  let f := fun i j k l : Fin 29 => afH false x (acDen 29 i j k l)
  have o (σ : Perm (Fin 29)) : aaOne σ x = Study03.total (fun i j => f i j (σ i) (σ j)) := by
    simp only [aaOne,Study03.total, Study03.off, acAtomLog,f,afH, Bool.false_eq_true,ite_false]
  rw [aaG,o,show (∑ σ : Perm (Fin 29), aaOne σ x) =
      ∑ σ : Perm (Fin 29), Study03.total (fun i j => f i j (σ i) (σ j))
      from sum_congr rfl (fun σ _ => o σ),zPairTable (by decide) f]
  rw [afPairs,afFlat,afSum,afSum]
  simp only [List.map_map,Function.comp_def,afSum]
  norm_num
  rfl

theorem afEP (a : AFPair) : 0 < afE a := Nat.pos_of_mul_pos_right (acDenPos 29 a.1 a.2 a.1 a.2)
theorem afLP (a : AFPair) : 0 < afL a := Nat.pos_of_mul_pos_left (acDenPos 29 a.1 a.2 a.1 a.2)
private theorem afConst (c : ℝ) : (afP.map fun _ => c).sum = 812*c := by
  rw [List.map_const',List.sum_replicate,afLen,nsmul_eq_mul]
  norm_num

theorem afTable (r : Bool) (x : ℝ) :
    aaG 29 x = (afP.map fun a => afH r x (afO a)).sum -
      (afPairs.map fun a => afH r x (afN a)).sum / 812 := by
  cases r
  · exact afForward x
  have h (a b : AFPair) : afH true x (afE a * afL b) =
      afH false x (afE a * afL b) + (Real.log (afE a)) + Real.log (afL b) + (-x) := by
    unfold afH
    simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_mul,
      Real.log_mul (Nat.cast_pos.mpr (afEP a)).ne' (Nat.cast_pos.mpr (afLP b)).ne']
    grind
  rw [afForward, afPairs,afFlat,afFlat]
  simp only [List.map_map,Function.comp_def,afN,afO,h,List.sum_map_add,afConst,List.sum_map_mul_left]
  ring

#print axioms afTable
end Pairing.Work.Growth
