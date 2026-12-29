import RimDecay
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def sqW (p : Pair) := 1/((p.1:ℝ)^2*p.2^2)
def phi (p : Pair) := 1/((p.1:ℝ)^3*p.2)+1/((p.1:ℝ)*p.2^3)-sqW p/2
lemma phiBound {p : Pair} {m : ℕ} (hp : p ∈ rim m) :
    0 ≤ phi p ∧ phi p ≤ pot p + pot p.swap := by
  obtain ⟨_,_,a,b,_⟩ := (box_mem p m).mp ((rm p m).mp hp).1
  have u : (1:ℝ) ≤ p.1 := by exact_mod_cast a
  have v : (1:ℝ) ≤ p.2 := by exact_mod_cast b
  unfold phi sqW pot
  constructor
  · field_simp
    nlinarith [sq_nonneg ((p.1:ℝ)-p.2)]
  · have h : 1/((p.1:ℝ)^3*p.2) ≤ 1/((p.1:ℝ)^2*p.2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr;norm_num)
    have k : 1/((p.1:ℝ)*p.2^3) ≤ 1/((p.2:ℝ)^2*p.1) := by
      rw [mul_comm (p.1:ℝ)]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr;norm_num)
    exact (sub_le_self _ (by positivity)).trans (add_le_add h k)

lemma phiLim : Tendsto (fun m => ∑ p ∈ rim m, phi p) atTop (𝓝 0) := by
  have t := rimLim.add rimLim
  rw [zero_add] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · exact fun _ => Finset.sum_nonneg fun _ hp => (phiBound hp).1
  intro m
  dsimp only
  refine le_trans (Finset.sum_le_sum fun p hp => (phiBound hp).2) ?_
  rw [Finset.sum_add_distrib,swapRim]

lemma sqLim : Tendsto (fun m => ∑ p ∈ box m, sqW p) atTop (𝓝 (5/2)) := by
  have t := (tendsto_const_nhds (x:=(5/2:ℝ))).sub phiLim
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h := balance m hm phi (fun p => sqW (L p)+sqW (Rr p)) (by
    intro p hp
    obtain ⟨_,a,b,_⟩ := (cm p m).mp hp
    simp only [phi,sqW,L,Rr,Nat.cast_add]
    field_simp
    ring)
  rw [branch m hm sqW]
  rw [show phi (1,1)=3/2 by norm_num [phi,sqW]] at h
  rw [show sqW (1,1)=1 by norm_num [sqW]]
  linarith

def coords (p : P) : Pair := (p.val.1+1,p.val.2+1)
lemma ontoBox (m : ℕ) :
    ((box m).preimage coords (by
      intro p _ q _ h
      simp [coords] at h
      exact Subtype.ext (Prod.ext h.1 h.2))).image coords = box m := by
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_preimage.mp hx
  rintro ⟨a,b⟩ hp
  obtain ⟨_,_,ha,hb,h⟩ := (box_mem _ _).mp hp
  change 0<a at ha
  change 0<b at hb
  let x : P := ⟨(a-1,b-1),by simp [prim,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb];exact h⟩
  have e : coords x=(a,b) := by simp [x,coords,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]
  exact Finset.mem_image.mpr ⟨x,Finset.mem_preimage.mpr (by rw [e];exact hp),e⟩

theorem zRatio : R 1 = 5/2 := by
  have inj : Function.Injective coords := by
    intro p q h
    simp [coords] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  let s (m : ℕ) := (box m).preimage coords (inj.injOn)
  have t : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b.sup fun p => p.val.1+p.val.2+2)] with m hm
    intro p hp
    have a := (Finset.le_sup (f:=fun p : P => p.val.1+p.val.2+2) hp).trans hm
    simp only [s,Finset.mem_preimage,box_mem,coords]
    exact ⟨by omega,by omega,by omega,by omega,p.property⟩
  have u := allEndpoint (by norm_num : (1:ℝ)/2<1)
  have l : Tendsto (fun m => ∑ p ∈ box m, sqW p) atTop (𝓝 (R 1)) := by
    apply (u.comp t).congr'
    filter_upwards with m
    rw [← ontoBox m,Finset.sum_image inj.injOn]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [both,sqW,coords,← square,inverse,castSize,one_div,mul_inv,inv_pow]
  exact tendsto_nhds_unique l sqLim
#print axioms zRatio
end Study03
