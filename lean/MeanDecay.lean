import RimDecay
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma costLim : Tendsto (fun m => ∑ p ∈ cut m, cost p) atTop (𝓝 1) := by
  have t := (tendsto_const_nhds (x:=(1:ℝ))).sub rimLim
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h := balance m hm pot cost (by
    intro p hp
    obtain ⟨_,a,b,_⟩ := (cm p m).mp hp
    rw [← add_assoc,← splitPot p a b])
  rw [show pot (1,1) = 1 by norm_num [pot]] at h
  linarith

lemma cutFees (m : ℕ) : ∃ s : Finset P, ∑ p ∈ s, fee p = 2 * ∑ p ∈ cut m, cost p := by
  let f : {p // p ∈ cut m} → P := fun p =>
    ⟨(p.val.1+p.val.2-1,p.val.1-1),by
      obtain ⟨_,a,b,c⟩ := (cm _ _).mp p.property
      unfold prim
      dsimp
      rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel a,Nat.gcd_comm]
      rw [add_comm p.val.1 p.val.2]
      exact Nat.coprime_add_self_right.mpr c⟩
  have lt (p : {p // p ∈ cut m}) : (f p).val.2 < (f p).val.1 := by
    have := (cm _ _).mp p.property
    dsimp [f];omega
  have inv (p : {p // p ∈ cut m}) : node (f p) = p.val := by
    have := (cm _ _).mp p.property
    apply Prod.ext <;> dsimp [node,f] <;> omega
  have inj : Function.Injective f := by
    intro p q h
    exact Subtype.ext (by rw [← inv p,h,inv])
  refine ⟨(cut m).attach.image f,?_⟩
  rw [Finset.sum_image inj.injOn,← Finset.sum_attach (cut m) cost,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [contribution _ (lt p),inv]
theorem sharpMean : Tendsto (fun m : ℕ => edges 1 m / m) atTop (𝓝 2) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨m,hm⟩ := ((costLim.const_mul 2).eventually (Ioi_mem_nhds (by linarith : a<2*(1:ℝ)))).exists
    obtain ⟨s,e⟩ := cutFees m
    have l : Tendsto (fun k => ∑ p ∈ s, piece 1 k p) atTop (𝓝 (∑ p ∈ s, fee p)) := by
      apply tendsto_finsetSum
      intro p _
      simpa [piece,fee_eq] using (shareLim p.val.1).const_mul (2*tri 1 p.val)
    rw [e] at l
    filter_upwards [l.eventually (Ioi_mem_nhds hm)] with k hk
    apply lt_of_lt_of_le hk
    have h := grouped 1 k
    rw [← h.tsum_eq]
    apply h.summable.sum_le_tsum
    intro p _
    unfold piece
    rw [← fee_eq]
    exact mul_nonneg (fee_nn p) (shareBound _ _).1
  · exact fun a ha => Eventually.of_forall fun m => (mean_upper m).trans_lt ha
#print axioms sharpMean
end Study03
