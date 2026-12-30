import AEScore
noncomputable section
namespace Pairing.Work.Growth.AX
open Finset Board
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
private abbrev P := Fin 20 × Fin 20
private def E (k : P) := aaDen k.1 k.2
private def V (k : P) := aaDen k.1 20 * aaDen k.2 20

private theorem oldData : ∀ i j : Fin 20, i ≠ j → 2 ≤ E (i,j) ∧ (E (i,j) ≠ 2 → 3 ≤ E (i,j)) := by decide +kernel
private theorem legData : ∀ i j : Fin 20, i ≠ j → 18 ≤ V (i,j) ∧ (V (i,j) ≠ 18 → 21 ≤ V (i,j)) := by decide +kernel
private theorem oldCount : ((acPairs 20).filter (fun k => E k = 2)).card = 20 := by decide +kernel
private theorem legCount : ((acPairs 20).filter (fun k => V k = 18)).card = 2 := by decide +kernel

private theorem edge (i j : ℕ) (a : ℝ) :
    Arrival.kernel a i j = ((aaDen i j : ℝ)⁻¹)^a := by
  rw [Halves.power,Study03.kernelValue]
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    have d : (Nat.gcd (i+1) (j+1))^2 ∣ (i+1)*(j+1) := by
      rw [sq]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact_mod_cast Nat.div_mul_cancel d
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]

private def scale (D : P → ℕ) (d : ℕ) (a : ℝ) (k : P) := ((d:ℝ) / D k)^a

private theorem avg {d e c : ℕ} {D : P → ℕ} {a : ℝ} (ap : 32 ≤ a)
    (data : ∀ i j : Fin 20, i ≠ j → d ≤ D (i,j) ∧ (D (i,j) ≠ d → e ≤ D (i,j)))
    (count : ((acPairs 20).filter (fun k => D k = d)).card = c)
    (dp : 0 < d) (de : d < e) (small : ((d:ℝ)/e)^32 ≤ 1/100) :
    aeAvg (acPairs 20) (scale D d a) ≤ ((c:ℝ) + 380/100)/380 := by
  have card : ((acPairs 20).card:ℝ) = 380 := by rw [aeCard]; norm_num
  have cmp : ∑ k ∈ acPairs 20, scale D d a k ≤
      ∑ k ∈ acPairs 20, ((if D k = d then (1:ℝ) else 0) + 1/100) := by
    apply sum_le_sum
    rintro ⟨i,j⟩ h
    have hl := data i j (mem_filter.mp h).2
    unfold scale
    split
    · rename_i he
      rw [he,div_self (by positivity),Real.one_rpow]; norm_num
    · rename_i ne
      have epos : 0 < (e:ℝ) := by exact_mod_cast dp.trans de
      rw [zero_add]
      refine (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (by positivity) epos (by exact_mod_cast hl.2 ne))
        (by linarith only [ap] : 0 ≤ a)).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_ge (by positivity)
        ((div_le_one epos).mpr (by exact_mod_cast de.le)) ap).trans ?_
      exact_mod_cast small
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,count,card] at cmp
  rw [aeAvg,card]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith


/-- The two distinct prime factors 3 and 7 do not force an eventual fall below one. -/
theorem above21 {a : ℝ} (ha : 32 ≤ a) : 1 < nScore a 21 := by
  have hu := avg ha oldData oldCount (by decide) (by decide) (by norm_num)
  have hv := avg ha legData legCount (by decide) (by decide) (by norm_num)
  let k : P := (6,13)
  have hit : k ∈ acPairs 20 := by decide +kernel
  have pos (j : P) : 0 ≤ scale E 2 a j * scale V 18 a j := by
    unfold scale; positivity
  have strong := single_le_sum (s := acPairs 20) (f := fun j => scale E 2 a j * scale V 18 a j) (fun j _ => pos j) hit
  have top : scale E 2 a k * scale V 18 a k = 1 := by
    rw [scale,scale,show E k = 2 by decide +kernel,show V k = 18 by decide +kernel]
    norm_num
  rw [top] at strong
  have lower : (1:ℝ)/380 ≤ aeAvg (acPairs 20) (fun j => scale E 2 a j * scale V 18 a j) := by
    rw [aeAvg,aeCard]
    norm_num
    linarith only [strong]
  have nn : 0 ≤ aeAvg (acPairs 20) (scale V 18 a) := by
    unfold aeAvg
    exact div_nonneg (sum_nonneg fun j _ => by unfold scale; positivity) (by positivity)
  have cov : 0 < aeCov (acPairs 20) (scale E 2 a) (scale V 18 a) := by
    have cmp := mul_le_mul hu hv nn (by positivity)
    rw [aeCov]
    norm_num at cmp
    linarith only [lower,cmp]
  have eqE : scale E 2 a = fun j : P => (2:ℝ)^a * aeW a j := by
    funext j
    rw [scale,aeW,edge,E,div_eq_mul_inv,Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  have eqV : scale V 18 a = fun j : P => (18:ℝ)^a * aeV a j := by
    funext j
    rw [scale,aeV,edge,edge,V,div_eq_mul_inv,Nat.cast_mul,mul_inv,
        Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  rw [eqE,eqV,aeCovScale] at cov
  rw [aeScoreIff a (by decide : 4 ≤ 21)]
  exact (mul_pos_iff_of_pos_left (by positivity)).mp cov

#print axioms above21
end Pairing.Work.Growth.AX

