import ACControlCore

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 800000
variable {m d : ℕ}

private theorem acFoldEq (m : ℕ) (f : ℕ → ℕ) :
    acFold m f = ∏ i : Fin m, f i := by
  induction m with
  | zero => simp [acFold]
  | succ m ih =>
    change acFold m f * f m = _
    rw [ih, Fin.prod_univ_castSucc]
    rfl

private theorem acDoubleEq (m : ℕ) (f : ℕ → ℕ → ℕ) :
    acDouble m f = acProd (fun i j : Fin m => f i j) := by
  rw [acDouble,acFoldEq,acProd]
  refine prod_congr rfl fun i _ => ?_
  rw [acFoldEq]
  refine prod_congr rfl fun j _ => ?_
  simp only [Nat.beq_eq,Fin.val_inj]

private theorem acCutoffEq (m d : ℕ) (i j k l : Fin m) :
    acCutoff m d i j k l = acCell m d i j k l := by
  simp only [acCutoff, acCell, Nat.ble_eq, max_def]

theorem acHighEq (m d : ℕ) : acHigh m d = acNum m d := by
  rw [acHigh,acNum,acDoubleEq]
  exact congrArg (fun f => acProd f ^ (m*(m-1))) (funext fun i => funext fun j =>
    acCutoffEq m d i j i j)

theorem acLowEq (m d : ℕ) : acLow m d = acDenom m d := by
  rw [acLow,acDenom,acDoubleEq]
  refine congrArg (acProd (m:=m)) (funext fun i => funext fun j => ?_)
  rw [acDoubleEq]
  exact congrArg (acProd (m:=m)) (funext fun k => funext fun l => acCutoffEq m d i j k l)

theorem acCheckPos (hm : 2 ≤ m) (hd : 0 < d)
    (test : Nat.ble (acLow m d + 1) (acHigh m d) = true) : 0 < aaG m (Real.log d) := by
  rw [acPos hm hd,← acLowEq,← acHighEq]
  exact Nat.lt_of_succ_le (Nat.ble_eq.mp test)

theorem acCheckNeg (hm : 2 ≤ m) (hd : 0 < d)
    (test : Nat.ble (acHigh m d + 1) (acLow m d) = true) : aaG m (Real.log d) < 0 := by
  rw [acNeg hm hd,← acLowEq,← acHighEq]
  exact Nat.lt_of_succ_le (Nat.ble_eq.mp test)
#print axioms acHighEq
#print axioms acLowEq
#print axioms acCheckPos
#print axioms acCheckNeg
end Pairing.Work.Growth
