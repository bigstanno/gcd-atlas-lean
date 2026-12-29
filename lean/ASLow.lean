import ASMoment
import ASExp
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2200000
variable {p q : ℕ} {a : ℝ}

private theorem asFromMoments (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {b M K : ℝ} (hm : 2 ≤ M) (H : 8*(64*(M-1)) ≤ K) (H' : 300*M ≤ K)
    (cap : ahB (2*(p*q)) (1/8) ≤ b)
    (check : ((↑(2*(p*q):ℕ):ℝ)*b)^2 ≤ (1-1/8)^2*(M*ahPop (2*(p*q))))
    (ha : 0 < a) (ua : a ≤ 1/8) (budget : K*a + 100*(64*(M-1))*a^2 ≤ 1595/1000) :
    1 < nScore a (2*(p*q)) := by
  have hn : 18 ≤ 2*(p*q) := by have := Nat.mul_le_mul pg (pg.trans le); omega
  have h : 2 ≤ 2*(p*q)-1 := by omega
  rw [aeShiftScore a (by omega)]
  exact asExpBudget hm H H' (aeNE h) (fun k _ => aeXPos k) (fun k _ => aeYPos k)
    (asXBound (by omega)) (asYBound (by omega) cap check)
    (by rw [aeCovEq h]; exact af18.1.trans_le (abMinimum hp hq pg le).1) ha ua budget

theorem asWide (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (ha : 0 < a) (ua : a ≤ 1/1024) : 1 < nScore a (2*(p*q)) := by
  refine asFromMoments hp hq pg le (M:=7/2) (K:=1280)
    (by norm_num) (by norm_num) (by norm_num) (asBAll hp hq pg le) ?_ ha (by linarith) ?_
  · have h : (18:ℝ) ≤ (↑(2*(p*q):ℕ):ℝ) := by
      exact_mod_cast (show 18 ≤ 2*(p*q) by have := Nat.mul_le_mul pg (pg.trans le); omega)
    unfold ahPop
    generalize (↑(2*(p*q):ℕ):ℝ) = x at *
    nlinarith only [h, sq_nonneg (x-18)]
  · linarith only [ua,pow_le_pow_left₀ ha.le ua 2]

theorem asLarge (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (big : 256 ≤ q) (ha : 0 < a) (ua : a ≤ 1/512) : 1 < nScore a (2*(p*q)) := by
  refine asFromMoments hp hq pg le (M:=5/2) (K:=768)
    (by norm_num) (by norm_num) (by norm_num) (asBLarge hp hq pg le big) ?_ ha (by linarith) ?_
  · have h : (1536:ℝ) ≤ (↑(2*(p*q):ℕ):ℝ) := by
      exact_mod_cast (show 1536 ≤ 2*(p*q) by have := Nat.mul_le_mul pg big; omega)
    unfold ahPop
    generalize (↑(2*(p*q):ℕ):ℝ) = x at *
    nlinarith only [h, sq_nonneg (x-1536)]
  · linarith only [ua,pow_le_pow_left₀ ha.le ua 2]

#print axioms asWide
#print axioms asLarge
end Pairing.Work.Growth
