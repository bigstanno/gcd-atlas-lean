import Limit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set
namespace Atlas
lemma seriesSum {r : ℝ} (hr : 1 < r) :
    Summable (fun i : ℕ => ((i:ℝ)+1)^(-r)) := by
  simpa using (summable_nat_add_iff 1).2
    (Real.summable_nat_rpow.mpr (show -r < -1 by linarith))

lemma zeta_bounds {r : ℝ} (hr : 1 < r) :
    1 ≤ zetaPos r ∧ 1/(r-1) ≤ zetaPos r ∧ zetaPos r ≤ 1+1/(r-1) := by
  have hn : -r < -1 := by linarith
  have anti : AntitoneOn (fun x : ℝ => x ^ (-r)) (Ici (1:ℝ)) :=
    fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) h (by linarith)
  have nn : ∀ x ∈ Ioi (1:ℝ), 0 ≤ x ^ (-r) :=
    fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _
  have hi := integrableOn_Ioi_rpow_of_lt hn zero_lt_one
  have id := integral_Ioi_rpow_of_lt hn zero_lt_one
  rw [Real.one_rpow, show -r+1= -(r-1) by ring, neg_div_neg_eq] at id
  have left := AntitoneOn.integral_le_tsum_comp_add (f := fun x : ℝ => x^(-r)) 1
    (by simpa using anti) (Real.summable_nat_rpow.mpr hn) (by simpa using nn)
  have right := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x^(-r)) 1
    (by simpa using anti) (by simpa using hi) (by simpa using nn)
  refine ⟨?_, ?_, ?_⟩
  · unfold zetaPos
    rw [(seriesSum hr).tsum_eq_zero_add]
    simp only [Nat.cast_zero,zero_add,Real.one_rpow]
    exact le_add_of_nonneg_right (tsum_nonneg fun i => by positivity)
  · simpa only [Nat.cast_one,Nat.cast_add,id,zetaPos] using left
  · unfold zetaPos
    rw [(seriesSum hr).tsum_eq_zero_add]
    simp only [Nat.cast_zero,zero_add,Real.one_rpow]
    apply add_le_add_right
    simpa only [Nat.cast_one,Nat.cast_add,id] using right

def harmonic (s : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, ((i:ℝ)+1)^(-s)

lemma harmonic_bound {s : ℝ} (hs : s ∈ strip) (n : ℕ) :
    harmonic s n ≤ ((n:ℝ)+1)^(1-s) / (1-s) := by
  obtain ⟨hl,hr⟩ := hs
  have anti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Icc (1:ℝ) (1+n)) :=
    fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx.1) h (by linarith)
  have b := anti.sum_le_integral
  rw [integral_rpow (Or.inl (by linarith : (-1:ℝ)< -s)), Real.one_rpow,
    show -s+1=1-s by ring, add_comm (1:ℝ) n] at b
  have extra : harmonic s n ≤ harmonic s (n+1) := by
    unfold harmonic
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (by positivity)
  apply extra.trans
  unfold harmonic
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_add,Real.one_rpow]
  have bound : (∑ i ∈ Finset.range n, ((↑(i+1):ℝ)+1)^(-s)) ≤
      (((n:ℝ)+1)^(1-s)-1)/(1-s) := by
    simpa only [add_comm (1:ℝ)] using b
  have := (le_div_iff₀ (sub_pos.mpr hr)).mp bound
  apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
  linarith

def term (s : ℝ) (n : ℕ) := harmonic s n * ((n:ℝ)+1)^(-s-1)

lemma term_bound {s : ℝ} (hs : s ∈ strip) (n : ℕ) :
    term s n ≤ (1/(1-s))*((n:ℝ)+1)^(-(2*s)) := by
  have a : 0 < (n:ℝ)+1 := by positivity
  unfold term
  refine (mul_le_mul_of_nonneg_right (harmonic_bound hs n) (by positivity :
    0 ≤ ((n:ℝ)+1)^(-s-1))).trans ?_
  rw [div_mul_eq_mul_div, ← Real.rpow_add a, show 1-s+(-s-1)= -(2*s) by ring]
  exact le_of_eq (by ring)

lemma mass_estimate {s : ℝ} (hs : s ∈ strip) :
    0 < mass s ∧ mass s ≤ 2 * (1/(1-s) * zetaPos (2*s)) := by
  have hl := hs.1
  have t : 1 < 2*s := by linarith
  have nonneg : ∀ i, 0 ≤ term s i := by
    intro i
    unfold term harmonic
    positivity
  have d := (seriesSum t).mul_left (1/(1-s))
  have u := Summable.of_nonneg_of_le nonneg (term_bound hs) d
  have pos := u.tsum_pos nonneg 1 (by simp [term,harmonic]; positivity)
  have compare := u.tsum_le_tsum (term_bound hs) d
  rw [(seriesSum t).tsum_mul_left] at compare
  have big := (zeta_bounds (show 1<2*s+1 by linarith)).1
  change 0 < 2 * (∑' n, term s n) / zetaPos (2*s+1) ∧
      2 * (∑' n, term s n) / zetaPos (2*s+1) ≤ _
  exact ⟨div_pos (by positivity) (by linarith),
    (div_le_self (by positivity) big).trans (by unfold zetaPos; linarith)⟩

lemma denom_estimate {s : ℝ} (hs : s ∈ strip) :
    0 < denominator s ∧ denominator s ≤ 6*zetaPos (2*s)/(1-s)^2 := by
  have a := hs.1
  have b := hs.2
  have c : 0 < 1-s := by linarith
  have r := mass_estimate hs
  have u := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) b.le
  have v := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : -s≤0)
  rw [Real.rpow_one] at u
  rw [Real.rpow_zero] at v
  have w : (2:ℝ)^s+2^(-s) ≤ 3 := by linarith
  have p : 0 < (2:ℝ)^s+2^(-s) := by positivity
  unfold denominator
  refine ⟨div_pos (mul_pos r.1 p) c, ?_⟩
  refine (div_le_div_of_nonneg_right (mul_le_mul r.2 w p.le (r.1.le.trans r.2)) c.le).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma numerator_estimate {s : ℝ} (hs : s ∈ strip) :
    zetaPos (2*s) * (zetaPos (2*s)^2 - 5/4) ≤ numerator s := by
  have a := hs.1
  have b := hs.2
  let z := zetaPos (2*s)
  let u := (2:ℝ)^(-2*s)
  have zp : 0 < z := lt_of_lt_of_le zero_lt_one (zeta_bounds (show 1<2*s by linarith)).1
  have z4 := zeta_bounds (show 1<4*s by linarith)
  have hp : 0 < zetaPos (4*s) := by linarith [z4.1]
  have hq : zetaPos (4*s) ≤ 2 := by
    have h : 1/(4*s-1) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
    linarith [z4.2.2]
  have up : 0 < u := by unfold u; positivity
  have ub : 1/4 ≤ u := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : -(2:ℝ) ≤ -2*s)
    norm_num [Real.rpow_neg] at h
    simpa only [u,neg_mul,Real.rpow_neg (by norm_num : (0:ℝ)≤2)] using h
  have ut : u ≤ 1/2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : -2*s ≤ -(1:ℝ))
    norm_num [Real.rpow_neg] at h
    simpa only [u,neg_mul,Real.rpow_neg (by norm_num : (0:ℝ)≤2)] using h
  have br : 2 ≤ 1/u+(1-u)*(3-u)/(1+u) := by
    have m : 2 ≤ 1/u := (le_div_iff₀ up).2 (by linarith)
    exact m.trans (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (by linarith) (by linarith)) (by linarith)))
  have adj : -5/4 ≤ 3-u-1/u := by
    have m : u*u ≤ u/2 := by nlinarith
    rw [le_sub_comm, div_le_iff₀ up]
    nlinarith
  have main : z^3 ≤ z^3/zetaPos (4*s)*(1/u+(1-u)*(3-u)/(1+u)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (hq.trans br) (by positivity)
  unfold numerator
  change z*(z^2-5/4) ≤ z^3/zetaPos (4*s)*(1/u+(1-u)*(3-u)/(1+u))+z*(3-u-1/u)
  linarith [mul_le_mul_of_nonneg_left adj zp.le]

lemma before {s : ℝ} (hs : s ∈ strip) (small : s ≤ 9/16) : denominator s < numerator s := by
  have a := hs.1
  have z : 8 ≤ zetaPos (2*s) := by
    have b : 1 < 2*s := by linarith
    exact le_trans ((le_div_iff₀ (by linarith : 0 < 2*s-1)).2 (by linarith)) (zeta_bounds b).2.1
  apply lt_of_le_of_lt (denom_estimate hs).2
  apply lt_of_lt_of_le _ (numerator_estimate hs)
  have h : (7/16:ℝ)^2 ≤ (1-s)^2 := by nlinarith
  have hz := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 8) z
  rw [mul_comm 6,mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ (by linarith)
  have hh : 6/(1-s)^2 ≤ 32 := (div_le_iff₀ (by linarith)).2 (by linarith)
  linarith


lemma numerator_pos {s : ℝ} (hs : s ∈ strip) : 0 < numerator s := by
  have hl := hs.1
  have hr := hs.2
  have sz := seriesSum (show 1<2*s by linarith)
  have z : 5/4 ≤ zetaPos (2*s) := by
    have eq := sz.tsum_eq_zero_add
    have ss : Summable (fun i : ℕ => ((↑(i+1):ℝ)+1)^(-(2*s))) := (summable_nat_add_iff 1).mpr sz
    rw [ss.tsum_eq_zero_add] at eq
    unfold zetaPos
    rw [eq]
    have lo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
       (by linarith : -(2:ℝ) ≤ -(2*s))
    have m : (1:ℝ)/4 ≤ 2^(-(2*s)) := by
      refine le_trans ?_ lo
      norm_num [Real.rpow_neg]
    simp only [Nat.cast_zero,zero_add,Real.one_rpow,Nat.cast_one,one_add_one_eq_two]
    have aux : 0 ≤ ∑' b : ℕ, ((↑(b+1+1):ℝ)+1)^(-(2*s)) :=
        tsum_nonneg fun i => by positivity
    linarith
  apply lt_of_lt_of_le _ (numerator_estimate hs)
  have sq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 5/4) z
  exact mul_pos (by linarith) (by linarith)

#print axioms before
#print axioms numerator_pos
end Atlas

