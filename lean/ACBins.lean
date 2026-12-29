import ACBox
import ACFirstTable
noncomputable section
namespace Pairing.Work.Growth
open Finset ArithmeticFunction
open scoped ArithmeticFunction
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {m : ℕ}

attribute [local irreducible] aaG aaObs aaNull aaObservedBins aaNullBins
def acRise (s : ℕ → ℕ) (i : ℕ) : ℤ := (s (i+1):ℤ) - (s i:ℤ)
def acFall (s : ℕ → ℕ) (n i : ℕ) : ℤ :=
  acRise s i + 2*(200-(i:ℤ))*n - acRise s 200

def acBack (l : List ℕ) (x : ℝ) := (l.map fun d : ℕ => max (Real.log (d:ℝ)-x) 0).sum

private theorem acRiseCons (l : List ℕ) (d i : ℕ) :
    acRise (aaSum (d::l)) i = acSlopeI i (d^8).log2 + acRise (aaSum l) i := by
  simp only [acRise, aaSum, List.map_cons, List.sum_cons, acSlopeI, Nat.cast_add]
  ring

private theorem acFallCons (l : List ℕ) (d i : ℕ) :
    acFall (aaSum (d::l)) (d::l).length i =
      acRevI i (d^8).log2 + acFall (aaSum l) l.length i := by
  simp only [acFall, acRiseCons, acRevI, List.length_cons, Nat.cast_succ]
  ring

theorem acBoxes (l : List ℕ) (bound : ∀ d ∈ l, 0 < d ∧ d ≤ 19476288)
    {i : ℕ} {x : ℝ} (hi : 2 ≤ i) (lo : (i:ℝ)*aaStep ≤ x) (up : x ≤ ((i:ℝ)+1)*aaStep) :
    ((acRise (aaSum l) (i-2):ℝ)*aaStep ≤ 2*aaFirst l x ∧
     2*aaFirst l x ≤ (acRise (aaSum l) (i+1):ℝ)*aaStep) ∧
    ((acFall (aaSum l) l.length (i+1):ℝ)*aaStep ≤ 2*acBack l x ∧
     2*acBack l x ≤ (acFall (aaSum l) l.length (i-2):ℝ)*aaStep) := by
  induction l with
  | nil => simp [acFall,acRise,aaSum,aaFirst,acBack]
  | cons d l ih =>
    have bd := bound d List.mem_cons_self
    have t := ih (fun k hk => bound k (List.mem_cons_of_mem _ hk))
    have q := acBinBox hi bd.1 bd.2 lo up
    rw [show aaFirst (d::l) x = max (x-Real.log (d:ℝ)) 0 + aaFirst l x from rfl,
      show acBack (d::l) x = max (Real.log (d:ℝ)-x) 0 + acBack l x from rfl]
    simp only [acRiseCons, acFallCons, Int.cast_add,add_mul,mul_add]
    exact ⟨⟨add_le_add q.1.1 t.1.1,add_le_add q.1.2 t.1.2⟩,
      ⟨add_le_add q.2.1 t.2.1,add_le_add q.2.2 t.2.2⟩⟩

def acO (i : ℕ) := aaEval i aaObservedBins
def acN (i : ℕ) := aaEval i aaNullBins
def acPass (i : ℕ) : Bool :=
  decide (acRise acN (i+1) < 136 * acRise acO (i-2)) ||
  decide (acFall acN 18496 (i-2) < 136 * acFall acO 136 (i+1))

private theorem acTransfer {a b : ℤ} {u v : ℝ} (h : a < 136*b)
    (lower : (b:ℝ)*aaStep ≤ 2*u) (upper : 2*v ≤ (a:ℝ)*aaStep) :
    0 < 136*u-v := by
  have h' : (a:ℝ) < 136*(b:ℝ) := by exact_mod_cast h
  linarith only [lower,upper,mul_lt_mul_of_pos_right h' aaStepPos]

theorem acInterval {i : ℕ} {x : ℝ} (hi : 2 ≤ i) (lo : (i:ℝ)*aaStep ≤ x)
    (up : x ≤ ((i:ℝ)+1)*aaStep) (test : acPass i = true) : 0 < aaG 17 x := by
  have o := acBoxes aaObs (fun d hd => ⟨aaPos.1 d hd,
    (aaObsBounds d hd).2.trans (by decide)⟩) hi lo up
  have n := acBoxes aaNull (fun d hd => ⟨aaPos.2 d hd, (aaNullBounds d hd).2⟩) hi lo up
  rw [show aaSum aaObs = acO from funext aaObsEval, aaLengths.1] at o
  rw [show aaSum aaNull = acN from funext aaNullEval, aaLengths.2] at n
  have p : 0 < aaLin x := by
    simp only [acPass, Bool.or_eq_true, decide_eq_true_eq] at test
    rcases test with a|b
    · exact acTransfer a o.1.1 n.1.2
    · rw [aaLinFlip]
      have aux := acTransfer b o.2.1 n.2.2
      unfold acBack at aux
      exact aux
  linarith only [acLin x,p]

#print axioms acBoxes
#print axioms acInterval
end Pairing.Work.Growth
