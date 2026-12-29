import AHHighWitness

noncomputable section
namespace Pairing.Work.Growth
open Finset
variable {m p q : ℕ} {a : ℝ}

-- AFMean's weighted exponential estimate, used at the half exponent.
private theorem ahHighJensen {ι : Type} {s : Finset ι} (hs : s.Nonempty) {X : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < X i) {a : ℝ} (ha : 0 < a) (ua : a ≤ 1) :
    aeAvg s (fun i => X i ^ a) ≤ (aeAvg s X) ^ a := by
  let c := aeAvg s X
  have hc : 0 < c := div_pos (sum_pos hx hs) (Nat.cast_pos.mpr (card_pos.mpr hs))
  have h (i) (hi : i ∈ s) : c ^ (1-a) * X i ^ a ≤ a * X i + (1-a)*c := by
    have t := convexOn_exp.2 (Set.mem_univ (Real.log (X i))) (Set.mem_univ (Real.log c))
      ha.le (sub_nonneg.mpr ua) (by ring)
    rw [Real.rpow_def_of_pos hc,Real.rpow_def_of_pos (hx i hi),← Real.exp_add,
      add_comm,mul_comm (Real.log c),mul_comm (Real.log (X i))]
    simpa only [smul_eq_mul,Real.exp_log (hx i hi),Real.exp_log hc] using t
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hc (1-a))
  change _ ≤ c^(1-a) * c^a
  rw [← Real.rpow_add hc,sub_add_cancel,Real.rpow_one,← aeScale]
  refine (aeMono (g := fun i => a * X i + (1-a)*c) h).trans ?_
  rw [aeAdd,aeScale,aeConst hs]
  unfold c
  exact le_of_eq (by ring)

set_option maxHeartbeats 1600000

private theorem ahHighScale (a : ℝ) (i j : ℕ) :
    Arrival.kernel a i j = (Arrival.kernel (1/2) i j) ^ (2*a) := by
  rw [Halves.power a,Halves.power (1/2),← Real.rpow_mul (Study03.kn i j).le]
  rw [show (1/2:ℝ)*(2*a) = a by ring]

theorem ahHighMeanW (m : ℕ) (a : ℝ) : 0 ≤ aeAvg (acPairs m) (aeW a) :=
  div_nonneg (sum_nonneg fun _ _ => (ahHighKernelPos _ _ _).le) (by positivity)
theorem ahHighMeanV (m : ℕ) (a : ℝ) : 0 ≤ aeAvg (acPairs m) (aeV a) :=
  div_nonneg (sum_nonneg fun _ _ =>
    (mul_pos (ahHighKernelPos _ _ _) (ahHighKernelPos _ _ _)).le) (by positivity)

/-- Simultaneous interpolation at exponent one half. The two averages are
over the same off-diagonal pair set, and no independence is assumed. -/
theorem ahHighInterpolation (hm : 2 ≤ m) (ha : 0 < a) (ua : a ≤ 1/2) :
    let s := acPairs m
    aeAvg s (aeW a) * aeAvg s (aeV a) ≤
      (aeAvg s (aeW (1/2)) * aeAvg s (aeV (1/2))) ^ (2*a) := by
  intro s
  have w : aeW (m:=m) a = fun k => aeW (1/2) k ^ (2*a) := by
    funext k
    exact ahHighScale a _ _
  have v : aeV (m:=m) a = fun k => aeV (1/2) k ^ (2*a) := by
    funext k
    rw [aeV,aeV,Real.mul_rpow (ahHighKernelPos _ _ _).le (ahHighKernelPos _ _ _).le,
      ahHighScale a,ahHighScale a]
  have ow := ahHighJensen (aeNE hm) (X:=aeW (1/2)) (fun i _ => ahHighKernelPos _ _ _)
    (by positivity : 0 < 2*a) (by linarith)
  have ov := ahHighJensen (aeNE hm) (X:=aeV (1/2)) (fun i _ =>
    mul_pos (ahHighKernelPos _ _ _) (ahHighKernelPos _ _ _))
    (by positivity : 0 < 2*a) (by linarith)
  rw [← w] at ow
  rw [← v] at ov
  rw [Real.mul_rpow (ahHighMeanW _ _) (ahHighMeanV _ _)]
  exact mul_le_mul ow ov (ahHighMeanV _ _) (Real.rpow_nonneg (ahHighMeanW _ _) _)

/-- A product of half-power means is bounded by a logarithm divided by m³. -/
theorem ahHighHalf (hp : p.Prime) (hq : q.Prime) (hm : 2 ≤ 2*(p*q)-1) :
    let m := 2*(p*q)-1
    let s := acPairs m
    aeAvg s (aeW (1/2)) * aeAvg s (aeV (1/2)) ≤
      2048*(1+Real.log m)/(m:ℝ)^3 := by
  intro m s
  have mr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have pm : 0 < (m:ℝ) := by linarith
  have lg : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have whe : aeAvg s (aeW (1/2)) ≤ 8*(1+Real.log m)/(m:ℝ) := by
    rw [aeAs]
    refine (div_le_iff₀ (aePop hm)).mpr ((zEdgeHalf hm).trans ?_)
    rw [show 8*(1+Real.log m)/(m:ℝ)*(m*((m:ℝ)-1)) = 8*(1+Real.log m)*((m:ℝ)-1)
      by field_simp]
    linarith only [mul_nonneg (sub_nonneg.mpr mr) (show 0 ≤ 1+Real.log m by positivity)]
  have vle : aeAvg s (aeV (1/2)) ≤ (16/(m:ℝ))^2 := by
    refine (afOff hm (fun i => Arrival.kernel (1/2) i m)).trans ?_
    exact pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ => (ahHighKernelPos _ _ _).le) pm.le)
      (div_le_div_of_nonneg_right (zLegHalf hp hq) pm.le) 2
  refine (mul_le_mul whe vle (ahHighMeanV _ _) (by positivity)).trans_eq ?_
  ring

#print axioms ahHighInterpolation
#print axioms ahHighHalf
end Pairing.Work.Growth
