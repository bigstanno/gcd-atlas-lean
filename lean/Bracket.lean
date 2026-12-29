import Mathlib.NumberTheory.LSeries.WeakPNT
open Filter
noncomputable section
namespace Pairing
theorem bracket {ε : ℝ} (he : 0<ε) :
    ∀ᶠ T : ℝ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (1-ε)*T < p ∧ (p:ℝ)<T ∧ T < q ∧ (q:ℝ)≤(1+ε)*T := by
  let δ := min (ε/2) (1/2)
  have dp : 0<δ := by unfold δ; positivity
  have dl : 0<1-δ := by linarith [show δ≤1/2 from min_le_right _ _]
  have small : δ≤ε := by linarith [show δ≤ε/2 from min_le_left _ _]
  have t : Tendsto (fun x : ℝ => (1-δ)*x) atTop atTop := tendsto_id.const_mul_atTop dl
  filter_upwards [eventually_gt_atTop 0,t.eventually (Nat.eventually_exists_prime_mem_Ioc dp),
    Nat.eventually_exists_prime_mem_Ioc he] with T tp left right
  obtain ⟨p,prime,lo,hi⟩ := left
  obtain ⟨q,pr,a,b⟩ := right
  refine ⟨p,q,prime,pr,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) tp.le) lo,
    lt_of_le_of_lt hi ?_,a,b⟩
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left tp (by nlinarith)
#print axioms bracket
end Pairing
