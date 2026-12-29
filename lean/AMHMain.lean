import AMHEndpoint
import AMHConvex
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000

/-- Retaining the weighted progression of q-multiples over a p-dependent
shuffled bound covers the upper interval from 10^11, also for p=q. -/
theorem amhHighBlock {p q : ℕ} {K : Finset ℕ} {a : ℝ}
    (ks : K ⊆ Icc 1 (2*(p*q)-1)) (one : 1 ∈ K) (inc : q ∈ K)
    (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (size : 10^11 ≤ 2*(p*q)) (lo : 3/8 ≤ a) (hi : a ≤ 1/2) :
    ahDom (2*(p*q)) a K := by
  have ha : 0 < a := by linarith
  have hn : 4 ≤ 2*(p*q) := by omega
  apply akTransfer ha ks
  have xpos : 0 < (↑(2*(p*q):ℕ):ℝ)-1 := by
    have b : (4:ℝ) ≤ (↑(2*(p*q):ℕ):ℝ) := by exact_mod_cast hn
    linarith
  have upper := (amhHalf hp hq pg size).trans_le
    (mul_le_mul_of_nonneg_right (amhFactorLo (↑(2*p:ℕ):ℝ)) (by positivity))
  have h := amhInterpolate hn (amhThreeEighths hp hq pg le size) upper lo hi
  unfold ajNull at h
  dsimp only at h
  rw [← mul_assoc] at h
  exact h.trans_le (amhStrong ks hq one inc pg le size lo hi)

#print axioms amhHighBlock
end Pairing.Work.Growth
