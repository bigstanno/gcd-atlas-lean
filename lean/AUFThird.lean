import AUFMain
import AUFPrice
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n i j q : ℕ} {a : ℝ}

private theorem aufStrongDiv (hq : q.Prime) (ha : 0 ≤ a) {D : ℝ}
    (hd : (↑(6*q:ℕ):ℝ)^(2-6*a) / 2 ≤ D) :
    aufRetained q a / D ≤
      820*(↑(6*q:ℕ):ℝ)^(6*a-2) + 720*(↑(6*q:ℕ):ℝ)^(2*a-1) := by
  let n := (↑(6*q:ℕ):ℝ)
  have qp := hq.pos
  have np : 0 < n := by unfold n; positivity
  have dp : 0 < D := lt_of_lt_of_le (by positivity) hd
  apply (div_le_iff₀ dp).mpr
  refine (aufStrongMass hq ha).trans ?_
  apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd (by positivity))
  change 410 + 360*n^(1-4*a) = (820*n^(6*a-2) + 720*n^(2*a-1))*(n^(2-6*a)/2)
  rw [← mul_div_assoc,add_mul,mul_assoc,mul_assoc (720:ℝ),← Real.rpow_add np,
    ← Real.rpow_add np,show 6*a-2+(2-6*a)=0 by ring,
    show 2*a-1+(2-6*a)=1-4*a by ring, Real.rpow_zero]
  ring

theorem aufStrong (hq : q.Prime) (ha : 0 ≤ a) :
    let n := 6*q
    let b := 820*(n:ℝ)^(6*a-2) + 720*(n:ℝ)^(2*a-1)
    aufRetained q a / atNull n a ≤ b ∧ aufRetained q a / atObs n a ≤ b := by
  have p := hq.pos
  have t := aufBoth (show 6 ≤ 6*q by omega) ha
  exact ⟨aufStrongDiv hq ha t.1,aufStrongDiv hq ha t.2⟩

/-- Only ordinary labels contribute to this sum. -/
def aufOrdinary (q : ℕ) (a : ℝ) :=
  ∑ k ∈ acPairs (6*q-1) \ aufPairs q, aeW a k * aeV a k

theorem aufComplement (hq : 0 < q) (ha : 0 ≤ a) :
    aufOrdinary q a / atObs (6*q) a = 1 - aufRetained q a / atObs (6*q) a := by
  have p : 0 < atObs (6*q) a :=
    lt_of_lt_of_le (by positivity) (aufBoth (by omega : 6 ≤ 6*q) ha).2
  have sub : aufPairs q ⊆ acPairs (6*q-1) := filter_subset _ _
  have eq : aufOrdinary q a + aufRetained q a = atObs (6*q) a := sum_sdiff sub
  rw [eq_sub_of_add_eq eq,sub_div,div_self p.ne']

/-- Towards the small-exponent side, almost all observed mass comes from
pairs of ordinary labels. The five labels with all their mixed pairs
also contribute arbitrarily little compared with the full baseline. -/
theorem aufThird (ha : 0 ≤ a) (small : a < 1/3) {ε : ℝ} (ep : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      (0 ≤ aufRetained q a / atNull (6*q) a ∧ aufRetained q a / atNull (6*q) a < ε) ∧
      (1-ε < aufOrdinary q a / atObs (6*q) a ∧ aufOrdinary q a / atObs (6*q) a ≤ 1) := by
  have grow : Tendsto (fun q : ℕ => (↑(6*q:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f:=id) (fun q => (show q ≤ 6*q by omega)) tendsto_id)
  have lim : Tendsto (fun q : ℕ =>
      820*(↑(6*q:ℕ):ℝ)^(6*a-2) + 720*(↑(6*q:ℕ):ℝ)^(2*a-1)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2-6*a)).comp grow).const_mul 820
    have k := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1-2*a)).comp grow).const_mul 720
    simpa only [mul_zero,add_zero,Function.comp_def,neg_sub] using h.add k
  obtain ⟨Q,b⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds ep))
  refine ⟨Q,fun q hq h => ?_⟩
  have s := aufStrong hq ha
  have w := aufBound hq.pos ha
  rw [aufComplement hq.pos ha]
  exact ⟨⟨w.1.1,s.1.trans_lt (b q h)⟩,sub_lt_sub_left (s.2.trans_lt (b q h)) _,
    sub_le_self _ w.2.1⟩

#print axioms aufStrong
#print axioms aufComplement
#print axioms aufThird
end Pairing.Work.Growth
