import Selection
open Filter
open scoped Topology
namespace Pairing.Board
noncomputable section
set_option maxHeartbeats 2400000
variable {ι : Type*} {l : Filter ι} {P Q R : ι → ℕ} {k E S D : ι → ℝ} {K H d M : ℝ}
lemma negligible (hp : Tendsto (fun i => (P i:ℝ)) l atTop)
    (hk : Tendsto k l (𝓝 K)) (d : ℝ) :
    Tendsto (fun i => coord d (k i) (P i) (P i)) l (𝓝 0) := by
  have t := (tendsto_rpow_atTop (show 0<star-2 by linarith [starBounds.1])).comp hp
  have v := hk.mul (t.inv_tendsto_atTop.mul_const (Real.exp (-d)))
  rw [zero_mul,mul_zero] at v
  apply v.congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 1)] with i hi
  have b : (1:ℝ)<P i := hi
  have pp : (0:ℝ)<P i := by linarith
  have lp := Real.log_pos b
  change k i * (((P i:ℝ)^(star-2))⁻¹*_) = _
  rw [coord,r,ratio,scale,mul_assoc]
  congr 1
  conv_rhs => lhs; rw [← Real.rpow_one (P i:ℝ)]
  rw [← Real.rpow_add pp,alpha,Real.rpow_def_of_pos pp,Real.rpow_def_of_pos pp,
    ← Real.exp_neg,← Real.exp_add]
  congr 1
  field_simp
  <;> ring

theorem pairedPrimes
    (hp : Tendsto (fun i => (P i:ℝ)) l atTop)
    (hk : Tendsto k l (𝓝 K)) (kp : 0<K) (hd : Tendsto D l (𝓝 H))
    (pos : ∀ᶠ i in l, 0<E i ∧ 0<S i)
    (adj : ∀ᶠ i in l, Adjacent (aim d (k i) (P i)) (Q i) (R i))
    (left : ∀ᶠ i in l, Parts (P i) (Q i) (alpha d (P i)) d (k i) (E i) (S i) (D i) M)
    (right : ∀ᶠ i in l, Parts (P i) (R i) (alpha d (P i)) d (k i) (E i) (S i) (D i) M) :
    Tendsto (fun i => readout d (P i) (k i) (Q i) (R i) (obs d (P i) (Q i)) (obs d (P i) (R i)))
      l (𝓝 (profile H K d)) := by
  obtain ⟨ql,rl,s⟩ := tracked hp hk kp adj
  have order : ∀ᶠ i in l, 2≤P i ∧ P i<Q i ∧ P i<R i ∧ 0<E i ∧ 0<S i := by
    filter_upwards [pos,hp.eventually (eventually_ge_atTop 2),hk.eventually (lt_mem_nhds kp),
      (negligible hp hk d).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      ql.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),s] with i ps b a t v g
    have pp : (2:ℝ)≤P i := b
    have pp' : (0:ℝ)<P i := by linarith
    have monotone (n : ℕ) (h : coord d (k i) (P i) (P i)<coord d (k i) (P i) n) :
        P i<n := by
      have up : 0<scale (alpha d (P i)) (P i) := Real.rpow_pos_of_pos pp' _
      unfold coord r ratio at h
      rw [mul_lt_mul_iff_left₀ up,mul_lt_mul_iff_right₀ (show 0<k i from a)] at h
      exact_mod_cast h
    exact ⟨by exact_mod_cast pp,monotone _ (t.trans v),monotone _ ((t.trans v).trans (g.1.trans g.2)),ps⟩
  exact graphLaw hp hk kp hd ql rl order (s.mono fun _ h => ⟨h.1.trans h.2,h.1.le,h.2.le⟩)
    (left.and order |>.mono fun _ h => assemble h.2.1 h.2.2.1 h.1)
    (right.and order |>.mono fun _ h => assemble h.2.1 h.2.2.2.1 h.1)
#print axioms pairedPrimes
end
end Pairing.Board
