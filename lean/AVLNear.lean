import AVLCov
import AVLX
import AVLExp
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2400000
variable {n p q : ℕ} {a : ℝ}

/-- The covariance method covers a closed right endpoint 1/128. -/
theorem avlNear (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 256 ≤ q) (sz : 100000 ≤ 2*(p*q)) (up : 2*(p*q) ≤ 5000000)
    (ha : 0 < a) (hi : a ≤ 1/128) : 1 < nScore a (2*(p*q)) := by
  let n := 2*(p*q)
  have hn : 4 ≤ n := by unfold n; omega
  have hm : 2 ≤ n-1 := by omega
  have eq : n-1+1 = n := by omega
  rw [aeShiftScore a hn]
  refine avlExp (aeNE hm) (fun i _ => aeXPos i) (fun i _ => aeYPos i)
    (avlX sz) (asYBound hn (asBLarge hp hq pg le big) ?_) ?_ ha hi
  · unfold ahPop
    have h : (100000:ℝ) ≤ n := by exact_mod_cast sz
    change ((n:ℝ)*(63/50))^2 ≤ (1-1/8)^2*(52/25*((n-1:ℝ)*(n-2:ℝ)))
    nlinarith only [h,sq_nonneg ((n:ℝ)-100000)]
  · rw [aeCovEq hm]
    apply avlCov
    · unfold n; omega
    · rw [eq]; exact up
    · rw [eq]; exact dvd_mul_right _ _

#print axioms avlNear
end Pairing.Work.Growth
