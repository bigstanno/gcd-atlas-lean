import ABInterval
import ABMinimum
import AEScore
import AEMoment
import AEGcd
import AEExp
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 1800000
variable {m p q : ℕ}

theorem aeXBound (hm : 17 ≤ m) :
    aeAvg (acPairs m) (fun k => Real.exp (aeX k / 8)) ≤ 3 := by
  have h : 2 ≤ m := by omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have t := (div_le_iff₀ mp).mpr (aeTHalf hm)
  have g := (div_le_iff₀ (aePop h)).mpr (aeGcd h)
  refine (aeMono (s:=acPairs m) (fun k _ => aeJX k)).trans ?_
  simp only [aeAdd,aeScale]
  rw [aeLeft h (fun i : Fin m => Real.exp (aeT m i/2)),
    aeRight h (fun i : Fin m => Real.exp (aeT m i/2)),
    aeTotal (m:=m) (fun i j => Real.exp (abG i j /2))]
  unfold aeT
  linarith only [t,g]

theorem aeYBound (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    aeAvg (acPairs m) (fun k => Real.exp (aeY k / 8)) ≤ 19/3 := by
  intro m
  have hm : 17 ≤ m := by have := Nat.mul_le_mul pg (pg.trans le); unfold m; omega
  have h : 2 ≤ m := by omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have t := (div_le_iff₀ mp).mpr (aeTQuarter hm)
  have g := (div_le_iff₀ mp).mpr (aeLeg hp hq pg le)
  refine (aeMono (s:=acPairs m) (fun k _ => aeJY k)).trans ?_
  simp only [aeAdd,aeScale]
  rw [aeLeft h (fun i : Fin m => Real.exp (3*aeT m i/4)),
    aeRight h (fun i : Fin m => Real.exp (3*aeT m i/4)),
    aeLeft h (fun i : Fin m => Real.exp (3*abG i m/4)),
    aeRight h (fun i : Fin m => Real.exp (3*abG i m/4))]
  unfold aeT
  linarith only [t,g]

theorem aeWide (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {a : ℝ} (ha : 0 < a) (ua : a ≤ 1/2048) : 1 < nScore a (2*(p*q)) := by
  have hn : 18 ≤ 2*(p*q) := by have := Nat.mul_le_mul pg (pg.trans le); omega
  have hm : 17 ≤ 2*(p*q)-1 := by omega
  have h : 2 ≤ 2*(p*q)-1 := by omega
  rw [aeShiftScore a (by omega)]
  exact aeExpWide (aeNE h) (fun k _ => aeXPos k) (fun k _ => aeYPos k)
    (aeXBound hm) (aeYBound hp hq pg le)
    (by rw [aeCovEq h]; exact af18.1.trans_le (abMinimum hp hq pg le).1) ha ua
theorem aeNear (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {a : ℝ} (ha : 0 < a) (ua : a ≤ 1/4096) : 1 < nScore a (2*(p*q)) :=
  aeWide hp hq pg le ha (ua.trans (by norm_num))
#print axioms aeWide
#print axioms aeNear
end Pairing.Work.Growth
