import Parts
import Bracket
open Filter
open scoped Topology
namespace Pairing.Board
noncomputable section
set_option maxHeartbeats 2500000
variable {ι : Type*} {l : Filter ι} {P Q R : ι → ℕ} {k E S D : ι → ℝ} {K H d M : ℝ}
def aim (d k : ℝ) (p : ℕ) := (k*u d p)⁻¹
structure Adjacent (T : ℝ) (q r : ℕ) : Prop where
  left : q.Prime
  right : r.Prime
  low : (q:ℝ)<T
  high : T<r
  lower : ∀ j : ℕ, j.Prime → (j:ℝ)<T → j≤q
  upper : ∀ j : ℕ, j.Prime → T<j → r≤j

lemma aimLimit (hp : Tendsto (fun i => (P i:ℝ)) l atTop)
    (hk : Tendsto k l (𝓝 K)) (kp : 0<K) (d : ℝ) :
    Tendsto (fun i => aim d (k i) (P i)) l atTop := by
  have v := hk.mul (vanishes hp d)
  rw [mul_zero] at v
  apply Tendsto.inv_tendsto_nhdsGT_zero
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨v,?_⟩
  filter_upwards [hk.eventually (lt_mem_nhds kp), hp.eventually (eventually_gt_atTop 0)] with i a b
  change 0 < k i * u d (P i)
  have w : 0 < (P i:ℝ) := b
  exact mul_pos a (Real.rpow_pos_of_pos w _)

theorem tracked (hp : Tendsto (fun i => (P i:ℝ)) l atTop)
    (hk : Tendsto k l (𝓝 K)) (kp : 0<K)
    (adj : ∀ᶠ i in l, Adjacent (aim d (k i) (P i)) (Q i) (R i)) :
    Tendsto (fun i => coord d (k i) (P i) (Q i)) l (𝓝 1) ∧
    Tendsto (fun i => coord d (k i) (P i) (R i)) l (𝓝 1) ∧
    ∀ᶠ i in l, coord d (k i) (P i) (Q i)<1 ∧ 1<coord d (k i) (P i) (R i) := by
  have a := aimLimit hp hk kp d
  have eq (i : ι) (n : ℕ) :
      coord d (k i) (P i) n=(n:ℝ)/aim d (k i) (P i) := by
    unfold coord r ratio aim u
    rw [div_inv_eq_mul]
    ring
  have v : ∀ᶠ i in l, coord d (k i) (P i) (Q i)<1 ∧ 1<coord d (k i) (P i) (R i) := by
    filter_upwards [adj,a.eventually (eventually_gt_atTop 0)] with i h g
    rw [eq,eq,div_lt_one g,one_lt_div g]
    exact ⟨h.low,h.high⟩
  refine ⟨tendsto_order.2 ⟨?_,?_⟩,tendsto_order.2 ⟨?_,?_⟩,v⟩
  · intro b hb
    filter_upwards [adj,a.eventually (eventually_gt_atTop 0),
        a.eventually (bracket (show 0<1-b by linarith))] with i h g w
    obtain ⟨p,q,pr,_,lo,hi,_⟩ := w
    rw [eq,lt_div_iff₀ g]
    rw [sub_sub_cancel] at lo
    exact lo.trans_le (by exact_mod_cast h.lower p pr hi)
  · intro b hb;exact v.mono fun _ h => h.1.trans hb
  · intro b hb;exact v.mono fun _ h => hb.trans h.2
  intro b hb
  filter_upwards [adj,a.eventually (eventually_gt_atTop 0),
      a.eventually (bracket (show 0<(b-1)/2 by linarith))] with i h g w
  obtain ⟨p,q,_,pr,_,_,lo,hi⟩ := w
  rw [eq,div_lt_iff₀ g]
  have qr : (R i:ℝ)≤q := by exact_mod_cast h.upper q pr lo
  exact (qr.trans hi).trans_lt (mul_lt_mul_of_pos_right (by linarith) g)
#print axioms tracked
end
end Pairing.Board
