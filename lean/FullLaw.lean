import Peak
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

variable {d C M : ℝ}
lemma allFour (h : Reg (exponent d p) C p q) (ha : 5/2 ≤ exponent d p)
    (mb : 72*C ≤ M) (ef : 2*fee*K (exponent d p) < M*E (exponent d p))
    (kp : 0<K (exponent d p)) (ep : 0<E (exponent d p))
    (cr : 1/2 < coord d (K (exponent d p)) p q)
    (mc : cutK C < M*(K (exponent d p)*E (exponent d p)*S (exponent d p)))
    (me : extraK C < M*(K (exponent d p)*E (exponent d p)*S (exponent d p))) :
    FourBounds d M p q := by
  let a := exponent d p
  have pp : (0:ℝ)<p := by exact_mod_cast h.hp.pos
  have u0 : 0<u d p := Real.rpow_pos_of_pos pp _
  have mp : 0<M := by linarith [h.cp]
  have sp : 0<S a := by linarith [h.sp]
  have ez : 0<E a := ep
  have kz : 0<K a := kp
  have smp : 0≤sm a p := by unfold sm;positivity
  have bd : M * sm a p ≤ budget d M p := by
    have eq : u d p = p/(p:ℝ)^a := by
      change (p:ℝ)^(1-a)=_
      rw [Real.rpow_sub pp,Real.rpow_one]
    calc
      _ = M*(1/(p:ℝ))*u d p := by rw [eq,sm];field_simp
      _ ≤ _ := by unfold budget;gcongr; exact le_add_of_nonneg_left u0.le
  have x : K a*E a*S a = X a := by rw [K];field_simp
  have xp : 0<K a*E a*S a := by positivity
  have budget' (v : ℝ) (mv : v < M*(K a*E a*S a)) :
      v * sm a p ≤ budget d M p*(K a*E a*S a) := by
    linarith only [mul_le_mul_of_nonneg_right mv.le smp,mul_le_mul_of_nonneg_right bd xp.le]
  have u := cutLoss h ha
  have v := extraLoss h
  have pq : 0<p*q := Nat.mul_pos h.hp.pos h.hq.pos
  have mm : p*q ≤ m p q := by unfold m;omega
  have ml : 0<m p q := pq.trans_le mm
  have f := degreeLoss h.lo h.hi ml
  refine ⟨?_,?_,?_,?_⟩
  · apply (residualLoss h).trans
    have m1 := mul_le_mul_of_nonneg_left h.sp (mul_nonneg mp.le smp)
    change _ ≤ budget d M p*S a/4
    linarith only [m1,mul_le_mul_of_nonneg_right mb smp,mul_le_mul_of_nonneg_right bd sp.le]
  · have w := budget' _ mc
    rw [x] at w
    change 0≤K a*E a*S a-Y p 1 a ∧ K a*E a*S a-Y p 1 a ≤ budget d M p*(K a*E a*S a)
    rw [x]
    exact ⟨u.1,u.2.trans w⟩
  · exact ⟨v.1,v.2.trans (budget' _ me)⟩
  refine ⟨f.1,f.2.trans ?_⟩
  have k : 1 ≤ 2*K a * sm a p * (m p q:ℝ) := by
    have r1 : 1 ≤ 2*K a * sm a p * ((p:ℝ)*q) := by
      change (1:ℝ)/2<K a*q*(p:ℝ)^(1-a) at cr
      rw [Real.rpow_sub pp,Real.rpow_one] at cr
      unfold sm
      simp only [div_eq_mul_inv] at cr ⊢
      linarith only [cr]
    exact r1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast mm) (by positivity))
  have ff : 0 ≤ fee := f.1.trans f.2
  have i := mul_le_mul_of_nonneg_left k ff
  have r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ef.le smp) (Nat.cast_nonneg (α:=ℝ) (m p q))
  have s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bd ez.le) (Nat.cast_nonneg (α:=ℝ) (m p q))
  change fee ≤ budget d M p * E a * (m p q:ℝ)
  change 2*fee*K a*sm a p*(m p q:ℝ) ≤ M*E a*sm a p*(m p q:ℝ) at r
  linarith only [i,r,s]

variable {ι : Type*} {l : Filter ι} {P' L H : ι → ℕ}
theorem crossover (hp : Tendsto (fun i => (P' i:ℝ)) l atTop)
    (prime : ∀ᶠ i in l, (P' i).Prime)
    (adj : ∀ᶠ i in l, Adjacent (target d (P' i)) (L i) (H i)) :
    Tendsto (fun i => reading d (P' i) (L i) (H i)) l (𝓝 (profile (D star) (K star) d)) := by
  have ha : Tendsto (fun i => exponent d (P' i)) l (𝓝 star) := moving hp d
  have sl : Tendsto (fun i => S (exponent d (P' i))) l (𝓝 (S star)) := colN.lim ha
  have el : Tendsto (fun i => E (exponent d (P' i))) l (𝓝 (E star)) := edgeN.lim ha
  have k := (limits ha).1
  obtain ⟨sp,ep,kp,_⟩ := Coef.pos
  have xp := mul_pos (mul_pos kp ep) sp
  obtain ⟨c0,hc⟩ := exists_gt (max 32 (max (S star) (crossTerm (K star) d)))
  obtain ⟨b,sc,tc⟩ := (show 32<c0 ∧ S star<c0 ∧ crossTerm (K star) d<c0 by simpa only [max_lt_iff] using hc)
  let x := K star*E star*S star
  obtain ⟨M,hm⟩ := exists_gt (max (72*c0) (max (18*S star) (max (2*fee*K star/E star)
    (max (cutK c0/x) (extraK c0/x)))))
  simp only [max_lt_iff,div_lt_iff₀ ep,div_lt_iff₀ (show 0<x from xp)] at hm
  obtain ⟨mc,ms,mf,ma,mb⟩ := hm
  obtain ⟨ll,hl,_⟩ := tracked hp k kp adj
  have side (Z : ι → ℕ) (pr : ∀ᶠ i in l,(Z i).Prime)
      (t : Tendsto (fun i => coord d (K (exponent d (P' i))) (P' i) (Z i)) l (𝓝 1)) :
      ∀ᶠ i in l, FourBounds d M (P' i) (Z i) := by
    have rt := rate (d:=d) (q:=fun i => (Z i:ℝ)) hp
      (pr.mono fun i hi => by exact_mod_cast hi.pos) k kp t
    have cost := ((k.mul el).mul sl).const_mul M
    filter_upwards [prime,pr,hp.eventually (eventually_gt_atTop 2),
      ha.eventually (lt_mem_nhds (show 5/2<star by linarith [starBounds.1])),
      ha.eventually (gt_mem_nhds starBounds.2),sl.eventually (gt_mem_nhds sc),
      k.eventually (lt_mem_nhds kp),el.eventually (lt_mem_nhds ep),
      t.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
      (negligible hp k d).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      rt.eventually (gt_mem_nhds tc),cost.eventually (lt_mem_nhds ma),
      cost.eventually (lt_mem_nhds mb),
      (tendsto_const_nhds.mul k).eventually_lt (el.const_mul M) mf]
      with i primeP primeQ two lo hi small ki ei qi pi ti cu ex ed
    have pp : (0:ℝ)<P' i := by exact_mod_cast primeP.pos
    have u0 := Real.rpow_pos_of_pos pp (1-alpha d (P' i))
    have h : P' i<Z i := by
      have r := pi.trans qi
      unfold coord Pairing.r ratio Pairing.scale at r
      rw [mul_lt_mul_iff_left₀ u0,mul_lt_mul_iff_right₀ ki] at r
      exact_mod_cast r
    have g : Reg (exponent d (P' i)) c0 (P' i) (Z i) := ⟨primeP,primeQ,
      by exact_mod_cast two,h,by linarith only [lo],hi.le,b.le,small.le,
      ((div_lt_iff₀ u0).mp ti).le⟩
    exact allFour g lo.le mc.le ed ki ei qi cu ex
  exact paired hp adj (by linarith : 32≤M) ms (side L (adj.mono fun _ h => h.left) ll)
    (side H (adj.mono fun _ h => h.right) hl)
#print axioms crossover
end Pairing.Work
