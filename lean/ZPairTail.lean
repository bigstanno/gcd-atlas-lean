import ZHigh
import ZTriangle
import ZLabel
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {p q n : ℕ} {r : ℝ}

theorem zUnitPos (p : ℕ) : 0 < Study03.unit3 (p+1) := by
  unfold Study03.unit3
  positivity

theorem zPairDec (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    Antitone (zObs (2*(p*q)) (Study03.unit3 p)) := by
  have h := hp.pos
  apply zAntitone (by unfold Study03.unit3; positivity)
  intro i j ne
  have e := zTriangle hp hq pg le i.isLt j.isLt (fun k => ne (Fin.ext k))
  rw [show Study03.unit3 p = 1 / (4*(p:ℝ)^2) by unfold Study03.unit3; ring]
  exact e

theorem zNullLarge (hn : 4 ≤ n) (hr : 0 < r) {d : ℝ} (hd : 1 < d)
    (peak : ∃ σ : Perm (Fin (n-1)), ∀ a : ℝ, 0 ≤ a → d^a ≤ nShuffle a (n-1) σ / r^a) :
    Tendsto (zNull n r) atTop atTop := by
  obtain ⟨σ,term⟩ := peak
  apply tendsto_atTop.2
  intro M
  have gt := (tendsto_rpow_atTop_of_base_gt_one d hd).eventually
    (eventually_ge_atTop (M * Fintype.card (Perm (Fin (n-1)))))
  filter_upwards [gt,eventually_ge_atTop 0] with a h ha
  unfold zNull
  apply (le_div_iff₀ (by positivity)).mpr
  exact (h.trans (term a ha)).trans (single_le_sum (f:=fun τ => nShuffle a (n-1) τ / r^a)
    (fun τ _ => (div_pos (pShufflePos (by omega) τ a) (by positivity)).le) (mem_univ σ))

theorem zVanish (hn : 4 ≤ n) (hr : 0 < r)
    (dec : Antitone (zObs n r)) (big : Tendsto (zNull n r) atTop atTop) :
    Tendsto (fun a => nScore a n) atTop (𝓝 0) := by
  have lim : Tendsto (fun a => zObs n r 0 / zNull n r a) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp big).const_mul (zObs n r 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards with a
    rw [zScale n hr]
    exact (div_pos (zPos hn hr a).1 (zPos hn hr a).2).le
  · filter_upwards [eventually_ge_atTop 0] with a ha
    rw [zScale n hr]
    exact div_le_div_of_nonneg_right (dec ha) (zPos hn hr a).2.le

/-- For each fixed pair, including a repeated odd prime, the score
vanishes as the exponent tends to infinity. -/
theorem zPairLimit (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    Tendsto (fun a => nScore a (2*(p*q))) atTop (𝓝 0) := by
  have pn := hp.pos
  have nn := Nat.le_mul_of_pos_right p hq.pos
  have hn : 4 ≤ 2*(p*q) := by omega
  have hr : 0 < Study03.unit3 p := by unfold Study03.unit3; positivity
  have hd : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact zVanish hn hr (zPairDec hp hq pg le) (zNullLarge hn hr hd (zHighPair pg hq.pos))

theorem zLater (u : ℝ) (h : Tendsto (fun a => nScore a n) atTop (𝓝 0)) :
    ∃ b, u < b ∧ nScore b n < 1 :=
  ((eventually_gt_atTop u).and (h.eventually (gt_mem_nhds zero_lt_one))).exists

#print axioms zUnitPos
#print axioms zPairDec
#print axioms zNullLarge
#print axioms zVanish
#print axioms zPairLimit
#print axioms zLater
end Pairing.Work.Growth
