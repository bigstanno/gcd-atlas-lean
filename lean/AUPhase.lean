import AUAbove
import AUDShares
import AUDMixed
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

/-- Below one third, a fixed copy contributes a vanishing fraction.
This direction needs only a lower bound on the full mass. -/
theorem auBelow (pg : 3 ≤ p) (ha : 0 ≤ a) (sm : a < 1/3) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      0 ≤ atObs (2*p) a / atObs (2*(p*q)) a ∧
      atObs (2*p) a / atObs (2*(p*q)) a < ε := by
  have h : Tendsto (fun q : ℕ => (↑(2*(p*q):ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f:=id)
      (fun q => (show q ≤ 2*(p*q) by
        have := Nat.le_mul_of_pos_left q (show 0 < p by omega)
        omega)) tendsto_id)
  have t : Tendsto (fun q : ℕ => 2 * atObs (2*p) a / (↑(2*(p*q):ℕ):ℝ)^(2-6*a))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith : 0 < 2-6*a)).comp h)
  obtain ⟨Q,r⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds he))
  refine ⟨max 1 Q,fun q hq => ?_⟩
  have sz : 6 ≤ 2*(p*q) := by
    have := Nat.le_mul_of_pos_right p (show 0 < q by omega)
    omega
  have u := atdMass a (show 4 ≤ 2*p by omega)
  have v := atdMass a (show 4 ≤ 2*(p*q) by omega)
  have n : 0 < (↑(2*(p*q):ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2*(p*q))
  refine ⟨(div_pos u v).le,lt_of_le_of_lt ?_ (r q (by omega))⟩
  exact (div_le_div_of_nonneg_left u.le (by positivity) (aufBoth sz ha).2).trans_eq (by ring)

/-- At one third, neither ordinary pairs nor the five-label copy
can have a limiting share of zero or one. -/
theorem auCoexist (hq : q.Prime) (qg : 5 ≤ q) :
    let S := atObs (6*q) (1/3)
    let I := Set.Icc (1/36864:ℝ) (1-1/36864)
    atObs 6 (1/3) / S ∈ I ∧
      aufRetained q (1/3) / S ∈ I ∧
      aufOrdinary q (1/3) / S ∈ I := by
  apply audShares qg
  rw [show 6*q=2*(3*q) by ring]
  exact auCritical (by decide : Nat.Prime 3) hq

private theorem auZero (s : Finset (Fin m × Fin m)) :
    (∑ k ∈ s, aeW 0 k * aeV 0 k) = (s.card:ℝ) := by
  simp only [auObsDen,Real.rpow_zero,sum_const,nsmul_eq_mul,mul_one]

/-- Uniform lower bound on mass outside the copy at the critical exponent. -/
theorem auOutside (pg : 3 ≤ p) (qg : 2 ≤ q) :
    1/4 ≤ atObs (2*(p*q)) (1/3) - atObs (2*p) (1/3) := by
  let n := 2*(p*q)
  let s := (acPairs (n-1)).filter (fun k => q ∣ k.1.val+1 ∧ q ∣ k.2.val+1)
  let T := acPairs (n-1) \ s
  have sub : s ⊆ acPairs (n-1) := filter_subset _ _
  have pp : 0 < p := by omega
  have qp : 0 < q := by omega
  have n4 : 4*p ≤ n := by
    unfold n
    have := Nat.mul_le_mul_left p qg
    omega
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have card : (↑n:ℝ)^2/4 ≤ (T.card:ℝ) := by
    have e : atObs (2*p) 0 = ∑ k ∈ s, aeW 0 k * aeV 0 k := auhCopy pp qp _
    rw [atObs,auZero,auZero] at e
    have t := congrArg (fun j : ℕ => (j:ℝ)) (card_sdiff_add_card_eq_card sub)
    rw [Nat.cast_add,← e,aeCard,aeCard,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ 2*p),Nat.cast_one] at t
    have b : (6:ℝ) ≤ (↑(2*p:ℕ):ℝ) := by exact_mod_cast (by omega : 6 ≤ 2*p)
    have d : (2:ℝ)*↑(2*p:ℕ) ≤ n := by exact_mod_cast (by omega : 2*(2*p) ≤ n)
    unfold T
    nlinarith only [t,b,d,sq_nonneg ((n:ℝ)-6),sq_nonneg ((n:ℝ)-2*↑(2*p:ℕ)),mul_nonneg
      (sub_nonneg.mpr d) (show 0 ≤ (↑n:ℝ)+2*↑(2*p:ℕ) by positivity)]
  let x := (n:ℝ)^(-(2*(1/3:ℝ)))
  have xp : 0 ≤ x := by unfold x; positivity
  have m : n-1 < n := by omega
  have ha : (0:ℝ) ≤ 1/3 := by norm_num
  have w (k : Fin (n-1) × Fin (n-1)) : x ≤ aeW (1/3) k :=
    (aufKernel ha (k.1.isLt.trans m) (k.2.isLt.trans m)).1
  have v (k : Fin (n-1) × Fin (n-1)) : x*x ≤ aeV (1/3) k := by
    have b := (aufKernel ha (k.1.isLt.trans m) m).1
    exact mul_le_mul b (aufKernel ha (k.2.isLt.trans m) m).1 xp (xp.trans b)
  rw [auhCopy pp qp]
  change 1/4 ≤ (∑ k ∈ acPairs (n-1), aeW (1/3) k * aeV (1/3) k) -
    ∑ k ∈ s, aeW (1/3) k * aeV (1/3) k
  rw [← sum_sdiff sub,add_sub_cancel_right]
  calc
    (1:ℝ)/4 = (n:ℝ)^2 / 4 * (x * (x*x)) := by
      unfold x
      rw [← Real.rpow_two,div_mul_eq_mul_div,← Real.rpow_add np,← Real.rpow_add np,
        ← Real.rpow_add np,show (2:ℝ) + (-(2*(1/3)) + (-(2*(1/3)) + -(2*(1/3)))) = 0 by ring,
        Real.rpow_zero]
    _ ≤ (T.card:ℝ) * (x * (x*x)) := mul_le_mul_of_nonneg_right card (by positivity)
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun k _ => mul_le_mul (w k) (v k) (mul_nonneg xp xp) (xp.trans (w k))

theorem auBoundary (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) :
    atObs (2*p) (1/3) / atObs (2*(p*q)) (1/3) ∈
      Set.Icc (1/36864:ℝ) (1-1/73728) := by
  have u := (aufBoth (show 6 ≤ 2*p by omega) (show (0:ℝ) ≤ 1/3 by norm_num)).2
  rw [show (2:ℝ)-6*(1/3)=0 by norm_num,Real.rpow_zero] at u
  have out := auOutside pg hq.two_le
  have pos : 0 < atObs (2*(p*q)) (1/3) := by linarith
  have cap := auCritical hp hq
  exact ⟨(le_div_iff₀ pos).mpr (by linarith only [u,cap]),
    (div_le_iff₀ pos).mpr (by linarith only [out,cap])⟩

#print axioms auBelow
#print axioms auCoexist
#print axioms auOutside
#print axioms auBoundary

end Pairing.Work.Growth
