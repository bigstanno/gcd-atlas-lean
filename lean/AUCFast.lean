import AUCStart
noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 2500000

/-- Visit d,2d,... directly in both raw sums. -/
def aucShort (n d t r : ℕ) :=
  if d = 0 then alOff (n-1) (alMasked d t r)
  else alOff ((n-1)/d) (fun i => alDigit t (d*(i+1)-1) + r)

theorem aucShortEq (n d t r : ℕ) :
    aucShort n d t r = alOff (n-1) (alMasked d t r) := by
  unfold aucShort
  split
  · rfl
  next h =>
    have hd : 1 ≤ d := by omega
    have re := anReindex (n:=n) hd (fun i => (alMasked d t r i:ℝ)) (by
      intro i hi
      simp [alMasked,hi])
    have e (i : ℕ) : alMasked d t r (d*(i+1)-1) = alDigit t (d*(i+1)-1) + r := by
      have dp : 1 ≤ d*(i+1) := Nat.mul_pos hd (Nat.succ_pos i)
      rw [alMasked,Nat.sub_add_cancel dp,ite_eq_left (dvd_mul_right _ _)]
    simp only [e] at re
    have off := alOffCast ((n-1)/d+1) (fun i => alDigit t (d*(i+1)-1)+r)
    rw [Nat.add_sub_cancel] at off
    apply Nat.cast_injective (R:=ℝ)
    rw [off,alOffCast,re]

def aucP (n d : ℕ) (t : alTab) (Y : ℕ) :=
  let R := (n-1)*(n-2)*alD^2
  let X := aucShort n d t.x 1
  let Z := aucShort n d t.z 0
  let J := alDigit t.j (d-1)
  if d=1 then alD*R*(Z+R-(X+Y)) else (J-alD)*R*(Z-X)

def aucN (n d : ℕ) (t : alTab) (Y : ℕ) :=
  let R := (n-1)*(n-2)*alD^2
  let X := aucShort n d t.x 1
  let J := alDigit t.j (d-1)
  if d=1 then alD*(X-R)*(Y-R) else (J+1-alD)*X*(Y-R)

def aucCost (n : ℕ) (R : ℕ → ℕ) (l r : alTab) (u v : ℕ) :=
  ((List.range (n-1)).map fun i =>
    r.b^2 * l.k^2 * aucN n (R (i+1)) r v -
    l.b^2 * r.k^2 * aucP n (R (i+1)) l u).sum

theorem aucCostEq (n : ℕ) (R : ℕ → ℕ) (l r : alTab) :
    aucCost n R l r (alUpper (n-1) 1 l.y) (alUpper (n-1) 1 r.y) = anCost n R l r := by
  simp only [aucCost,anCost,alLoss,alLP,alHN,alLoP,alHiN,alUpper,alLower,aucN,aucP,aucShortEq]

theorem aucFast {n q i j : ℕ} {l r : alTab} {R : ℕ → ℕ}
    (hn : 4 ≤ n) (prime : q.Prime) (uq : q ≤ n-1)
    (good : anCheck n R) (left : aucPoint n i l = true) (right : aucPoint n j r = true)
    (u v : ℕ) (hu : alUpper (n-1) 1 l.y = u) (hv : alUpper (n-1) 1 r.y = v)
    (test : alHN n 1 l r + alHN n q l r + aucCost n R l r u v < alLP n 1 l r + alLP n q l r) :
    aucSpan n q i j := by
  rw [← hu,← hv,aucCostEq] at test
  exact aucSegment hn prime uq good left right test

#print axioms aucShortEq
#print axioms aucCostEq
#print axioms aucFast
end Pairing.Work.Growth
