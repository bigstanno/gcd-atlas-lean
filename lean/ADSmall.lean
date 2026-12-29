import ADLower

namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

/-- Upper integer rounding, at scale 10000, for an eligible leg product. -/
def adFee (T b : ℕ) : ℕ := if 2*b ≤ T then 10000 / b + 1 else 0

private def adCount (m : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) m

private theorem adCountEq (m : ℕ) (f : ℕ → ℕ) :
    adCount m f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [adCount]
  | succ m ih =>
    change adCount m f + f m = _
    rw [ih, Fin.sum_univ_castSucc]
    rfl

def adCharge (m T : ℕ) : ℕ :=
  adCount m fun i => adCount m fun j =>
    if Nat.beq i j then 0 else adFee T (aaDen i m * aaDen j m)

theorem adChargeEq (m T : ℕ) : adCharge m T =
    ∑ i : Fin m, ∑ j : Fin m, if i=j then 0 else adFee T (aaDen i m * aaDen j m) := by
  rw [adCharge,adCountEq]
  refine sum_congr rfl fun i _ => ?_
  rw [adCountEq]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.beq_eq,Fin.val_inj]

theorem adTinyPrime {r : ℕ} (hr : r.Prime) (lo : 3 ≤ r) (hi : r < 11) :
    r = 3 ∨ r = 5 ∨ r = 7 := by
  interval_cases r <;> first | decide | exact False.elim (by revert hr; decide)

/-- The six ordered-by-size prime pairs with 3 ≤ p ≤ q < 11. -/
theorem adSmall {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (small : q < 11) :
    let m := 2*(p*q)-1
    let t := adNext p q
    (∑ i : Fin m, ∑ j : Fin m, if i=j then 0 else adFee (t^2) (aaDen i m * aaDen j m)) * t^3 <
      200000 * (m-1) * (t-2*p) := by
  dsimp only
  rw [← adChargeEq]
  have ps := adTinyPrime hp pg (lt_of_le_of_lt le small)
  have qs := adTinyPrime hq (pg.trans le) small
  rcases ps with rfl|rfl|rfl <;> rcases qs with rfl|rfl|rfl
  all_goals first | exact False.elim (by revert le; decide) | decide +kernel

#print axioms adChargeEq
#print axioms adTinyPrime
#print axioms adSmall
end Pairing.Work.Growth
