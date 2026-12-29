import AUScale
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

def auPath : Filter (ℕ × ℝ) :=
  atTop ⊓ Filter.principal {z | z.1.Prime}

theorem auThreshold (Q : ℕ) (B : ℝ) :
    ∀ᶠ z in auPath, z.1.Prime ∧ Q ≤ z.1 ∧ B ≤ z.2 := by
  rw [auPath,eventually_inf_principal]
  exact eventually_atTop.mpr ⟨(Q,B),fun _ h k => ⟨k,h.1,h.2⟩⟩

private theorem auDecay (b d : ℝ) (hb : 0 ≤ b) (lt : b < 1) :
    Tendsto (fun z : ℕ × ℝ => b^(z.2-d)) auPath (𝓝 0) := by
  have h : Tendsto (fun z : ℕ × ℝ => z.2-d) auPath atTop := by
    refine tendsto_atTop.2 fun x => ?_
    exact (auThreshold 0 (x+d)).mono fun z hz => (le_sub_iff_add_le.mpr hz.2.2)
  exact (tendsto_rpow_atTop_of_base_lt_one b (by linarith) lt).comp h

theorem auVanishing (D : ℕ) :
    Tendsto (fun z : ℕ × ℝ => auErr D z.2) auPath (𝓝 0) := by
  have e := auDecay ((D:ℝ)/(D+1)) 1 (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith))
  simpa only [auErr,mul_zero] using e.const_mul (256 * (D:ℝ))

private theorem auSandwich (c : ℝ) {f g : ℕ × ℝ → ℝ} (lim : Tendsto g auPath (𝓝 0))
    (b : ∀ᶠ z in auPath, c ≤ f z ∧ f z ≤ c + g z) :
    Tendsto f auPath (𝓝 c) := by
  have h : Tendsto (fun z => c + g z) auPath (𝓝 c) := by
    simpa only [add_zero] using lim.const_add c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)

theorem auThree (hp : p.Prime) (pg : 3 ≤ p) :
    Tendsto (fun z => auS p z.1 z.2) auPath (𝓝 8) ∧
    Tendsto (fun z => auU p z.1 z.2) auPath (𝓝 1) ∧
    Tendsto (fun z => auV p z.1 z.2) auPath (𝓝 2) := by
  have e : Tendsto (fun z : ℕ × ℝ => 6 * ((2:ℝ)/3)^(z.2-2)) auPath (𝓝 0) := by
    simpa using (auDecay ((2:ℝ)/3) 2 (by norm_num) (by norm_num)).const_mul 6
  refine ⟨auSandwich 8 (auVanishing ((2*p)^2)) ?_,auSandwich 1 e ?_,
    auSandwich 2 (auVanishing (2*p)) ?_⟩
  · exact (auThreshold p 1).mono fun z h => auObserved hp h.1 pg h.2.1 h.2.2
  · refine (auThreshold p 2).mono fun z h => auoSharp ?_ (even_two_mul _) h.2.2
    have := Nat.le_mul_of_pos_right p h.1.pos
    omega
  · exact (auThreshold (p+1) 1).mono fun z h => auIncoming hp h.1 pg h.2.1 h.2.2

theorem auRatioLimit (hp : p.Prime) (pg : 3 ≤ p) :
    Tendsto (fun z => auRatio p z.1 z.2) auPath (𝓝 1) := by
  obtain ⟨s,u,v⟩ := auThree hp pg
  have nq : Tendsto (fun z : ℕ × ℝ => 2*(p*z.1)) auPath atTop := by
    refine tendsto_atTop.2 fun k => (auThreshold k 0).mono fun z hz => ?_
    have := Nat.le_mul_of_pos_left z.1 hp.pos
    exact hz.2.1.trans (by omega)
  have r : Tendsto (fun z : ℕ × ℝ => (↑(2*(p*z.1):ℕ):ℝ)) auPath atTop :=
    tendsto_natCast_atTop_atTop.comp nq
  have t := (s.div ((u.const_mul 4).mul v) (by norm_num)).mul
    ((r.const_div_atTop 1).const_sub 1)
  norm_num only [show (8:ℝ)/(4*1*2)*(1-0) = 1 by norm_num] at t
  exact t

#print axioms auThree
#print axioms auRatioLimit

end Pairing.Work.Growth
