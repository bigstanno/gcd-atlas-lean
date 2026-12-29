import AVSGap
import AVSOldCount
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem weak (i j : ℕ) (ne : i ≠ j)
    (h2 : ¬ (j+1 = 2*(i+1) ∨ i+1 = 2*(j+1)))
    (h3 : ¬ (j+1 = 3*(i+1) ∨ i+1 = 3*(j+1)))
    (h4 : ¬ (j+1 = 4*(i+1) ∨ i+1 = 4*(j+1))) :
    Arrival.kernel 1 i j ≤ 1/5 := by
  let g := Nat.gcd (i+1) (j+1)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨x,hx⟩ := (show g ∣ i+1 from Nat.gcd_dvd_left _ _)
  obtain ⟨y,hy⟩ := (show g ∣ j+1 from Nat.gcd_dvd_right _ _)
  have xp : 1 ≤ x := by by_contra! e; rw [show x=0 by omega,mul_zero] at hx; omega
  have yp : 1 ≤ y := by by_contra! e; rw [show y=0 by omega,mul_zero] at hy; omega
  have d : 5 ≤ x*y := by
    by_contra! t
    have xs : x ≤ 4 := by have := Nat.le_mul_of_pos_right x yp; omega
    have ys : y ≤ 4 := by have := Nat.le_mul_of_pos_left y xp; omega
    interval_cases x <;> interval_cases y <;> norm_num at t <;> omega
  have bound : 5 * g^2 ≤ (i+1)*(j+1) := by
    rw [hx,hy]
    calc
      _ ≤ (x*y)*g^2 := Nat.mul_le_mul_right _ d
      _ = _ := by ring
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,
      div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast bound

theorem avsOldMass (hm : 0 < m) :
    (∑ k ∈ acPairs m, aeW 1 k * 2) ≤ 4*(m:ℝ) := by
  have h := Study03.mean_upper m
  rw [Study03.edges_eq, ← Study03.bridge, div_le_iff₀ (by positivity), ← aeSum] at h
  rw [←sum_mul]
  unfold aeW
  linarith only [h]

theorem avsOldDecomp (hn : 6 ≤ n) (even : Even n) (ha : 1 ≤ a) :
    let z := (∑ k ∈ acPairs (n-1), aeW a k) * (2:ℝ)^a
    let b := ((n:ℝ)-2) + 2*↑((n-1)/3)*((2:ℝ)/3)^a + 2*↑((n-1)/4)*((1:ℝ)/2)^a
    b ≤ z ∧ z ≤ b + 9*((n:ℝ)-1)*((4:ℝ)/9)^a := by
  intro z b
  let m := n-1
  let s := acPairs m
  let t := avsClass m 2 ∪ avsClass m 3 ∪ avsClass m 4
  let f (k : Fin m × Fin m) := aeW 1 k * 2
  have ss : t ⊆ s := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)
  have bound (k) (hk : k ∈ s \ t) : f k ≤ 4/9 := by
    obtain ⟨h,e⟩ := mem_sdiff.mp hk
    change k ∈ acPairs m at h
    simp only [t,avsClass,mem_union,mem_filter,h,true_and,not_or] at e
    have ne : k.1.val ≠ k.2.val := fun eq => (mem_filter.mp h).2 (Fin.ext eq)
    have d := weak _ _ ne (not_or.mpr e.1.1) (not_or.mpr e.1.2) (not_or.mpr e.2)
    unfold f aeW
    linarith only [d]
  have hm : 0 < m := by unfold m; omega
  have nn (k) (_ : k ∈ s) : 0 ≤ f k := mul_nonneg (Study03.kn _ _).le (by norm_num)
  obtain ⟨l,h⟩ := avsTail sdiff_subset nn (avsOldMass hm) bound ha
  have u : ∑ i ∈ t, f i ^ a = b := by
    have dis23 := avsDisjoint m (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) (by decide)
    have dis24 := avsDisjoint m (by decide : 2 ≤ 2) (by decide : 2 ≤ 4) (by decide)
    have dis34 := avsDisjoint m (by decide : 2 ≤ 3) (by decide : 2 ≤ 4) (by decide)
    have d : (2:ℝ)*↑(m/2) = (n:ℝ)-2 := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (show 2*(m/2)+2=n by obtain ⟨k,hk⟩ := even; unfold m; omega)
    unfold t f
    rw [sum_union (disjoint_union_left.mpr ⟨dis24,dis34⟩),sum_union dis23,
      avsLayer m (by decide : 2 ≤ 2),avsLayer m (by decide : 2 ≤ 3),
      avsLayer m (by decide : 2 ≤ 4), d]
    norm_num only [Nat.cast_ofNat,show (2:ℝ)/2 = 1 by norm_num,
        show (2:ℝ)/4 = 1/2 by norm_num,Real.one_rpow,mul_one]
    rfl
  have eq : z = ∑ i ∈ s \ t, f i ^ a + b := by
    rw [← u,sum_sdiff ss]
    unfold z
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    unfold f aeW
    rw [Halves.power a,Real.mul_rpow (Study03.kn _ _).le (by norm_num)]
  have cast : (m:ℝ) = n-1 := by unfold m; rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  rw [cast] at h
  rw [eq]
  constructor <;> linarith only [l,h]

private theorem floorError {x y : ℝ} (hn : 6 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xs : x ≤ 1) (ys : y ≤ 1) :
    |(2*↑((n-1)/3) - 2/3*((n:ℝ)-2))*x + (2*↑((n-1)/4) - 1/2*((n:ℝ)-2))*y| ≤ 4 := by
  have l : (n:ℝ) ≤ 3*↑((n-1)/3)+3 := by exact_mod_cast (show n ≤ 3*((n-1)/3)+3 by omega)
  have h : (3:ℝ)*↑((n-1)/3) ≤ n := by exact_mod_cast (show 3*((n-1)/3) ≤ n by omega)
  have L : (n:ℝ) ≤ 4*↑((n-1)/4)+4 := by exact_mod_cast (show n ≤ 4*((n-1)/4)+4 by omega)
  have H : (4:ℝ)*↑((n-1)/4) ≤ n := by exact_mod_cast (show 4*((n-1)/4) ≤ n by omega)
  rw [abs_le]
  constructor <;> linarith only [xs,ys,hx,hy,mul_le_mul_of_nonneg_right l hx,
    mul_le_mul_of_nonneg_right h hx,mul_le_mul_of_nonneg_right L hy,mul_le_mul_of_nonneg_right H hy]

theorem avsOld (hn : 6 ≤ n) (even : Even n) (ha : 1 ≤ a) :
    let u := (∑ k ∈ acPairs (n-1), aeW a k) * (2:ℝ)^a / ((n:ℝ)-2)
    |u - (1 + 2/3*((2:ℝ)/3)^a + 1/2*((1:ℝ)/2)^a)| ≤
      8/(n:ℝ) + 14*((4:ℝ)/9)^a := by
  intro u
  have hr : (6:ℝ) ≤ n := by exact_mod_cast hn
  have d : 0 < (n:ℝ)-2 := by linarith
  have e := abs_le.mp (floorError hn (by positivity : 0 ≤ ((2:ℝ)/3)^a)
    (by positivity : 0 ≤ ((1:ℝ)/2)^a)
    (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith))
    (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)))
  have price : (4:ℝ) ≤ 8/n*(n-2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : (0:ℝ)<n)]
    linarith
  have more := mul_le_mul_of_nonneg_right hr (show 0 ≤ ((4:ℝ)/9)^a by positivity)
  have nn : 0 ≤ ((4:ℝ)/9)^a := by positivity
  obtain ⟨l,h⟩ := avsOldDecomp hn even ha
  unfold u
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ d,sub_le_iff_le_add,div_le_iff₀ d]
  constructor <;> linarith only [e.1,e.2,price,more,l,h,nn]

#print axioms avsOldMass
#print axioms avsOldDecomp
#print axioms avsOld
end Pairing.Work.Growth
