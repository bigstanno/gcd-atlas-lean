import HalfCore
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 3200000

def massV (n : ℕ) := ∑ i ∈ Finset.range (n-1), V (n-1) i
def term (d : ℕ) := harmonic s (d-1) / ((d:ℝ)*Real.sqrt d)
lemma sumHigh (n : ℕ) : harmonic s n ≤ 3 := by
  have a : 1<s := by norm_num [s]
  have l : HasSum (fun i => powN i s) (zetaPos s) := (seriesSum a).hasSum
  have u := (zeta_bounds a).2.2
  rw [← l.tsum_eq] at u
  refine (l.summable.sum_le_tsum (Finset.range n) (fun i _ => (pos i _).le)).trans ?_
  exact u.trans (by norm_num [s])

lemma powS (x : ℝ) (h : 0≤x) : x^s=x*Real.sqrt x := by
  rw [show s=(1:ℝ)+1/2 by norm_num [s],Real.rpow_add_of_nonneg h (by norm_num) (by norm_num),
      Real.rpow_one,Real.sqrt_eq_rpow]
lemma div_bound (n : ℕ) : massV n ≤ ∑ d ∈ n.divisors, term d := by
  let rows := Finset.range (n-1)
  let part (d : ℕ) := rows.filter (fun i => den n i = d)
  have eq : massV n = ∑ d ∈ n.divisors, ∑ i ∈ part d, V (n-1) i := by
    simp only [part, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i h
    simp [(reduce (n:=n) (i:=i) (Finset.mem_range.mp h)).1]
  rw [eq]
  refine Finset.sum_le_sum fun d hd => ?_
  let f (i : ℕ) := num n i-1
  have facts (i : ℕ) (h : i ∈ part d) :
      0 < num n i ∧ num n i < d ∧ i+1 = n/d*num n i ∧ Study03.V (n-1) i = 1/((num n i:ℝ)*d) := by
    obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp h
    exact (reduce (n:=n) (i:=i) (Finset.mem_range.mp hi)).2
  have inj : Set.InjOn f ↑(part d) := by
    intro i hi j hj e
    obtain ⟨p,_,a,_⟩ := facts i hi
    obtain ⟨q,_,b,_⟩ := facts j hj
    unfold f at e
    rw [show num n i=num n j by omega] at a
    omega
  let w (i : ℕ) := ((i:ℝ)+1)^(-s) / ((d:ℝ)*Real.sqrt d)
  have ss : (part d).image f ⊆ Finset.range (d-1) := by
    intro j hj
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hj
    have x := facts i h
    rw [Finset.mem_range]
    unfold f;omega
  unfold term harmonic
  rw [Finset.sum_div]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=w) ss
    (by intros;unfold w;positivity))
  rw [Finset.sum_image inj]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨p,_,_,a⟩ := facts i hi
  unfold Study03.V at a
  rw [V,power,a]
  unfold w f
  rw [Nat.cast_sub p, Nat.cast_one,sub_add_cancel,Real.rpow_neg (by positivity),one_div,Real.inv_rpow (by positivity),
    Real.mul_rpow (by positivity) (by positivity),powS (d:ℝ) (by positivity),mul_inv,div_eq_mul_inv]


end Halves
