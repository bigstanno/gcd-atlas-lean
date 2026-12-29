import Core03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def massV (n : ℕ) := ∑ i ∈ Finset.range (n-1), V (n-1) i
def hterm (d : ℕ) := harmonic 1 (d-1) / d
def den (n i : ℕ) := n / Nat.gcd (i+1) n
def num (n i : ℕ) := (i+1) / Nat.gcd (i+1) n
lemma reduce {n i : ℕ} (h : i < n-1) :
    den n i ∈ n.divisors ∧ 0 < num n i ∧ num n i < den n i ∧
    (i+1) = n / den n i * num n i ∧
    V (n-1) i = 1/((num n i:ℝ) * den n i) := by
  let g := Nat.gcd (i+1) n
  have hn : 0 < n := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have a : g * num n i = i+1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have b : g * den n i = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have p : 0 < num n i := Nat.pos_of_mul_pos_left (by omega : 0 < g * num n i)
  have r : num n i < den n i := (Nat.mul_lt_mul_left hg).mp (by omega)
  have f : n/den n i = g := by
    conv_lhs => lhs; rw [← b]
    exact Nat.mul_div_cancel _ (by omega)
  refine ⟨Nat.mem_divisors.mpr ⟨⟨g,by rw [mul_comm,b]⟩,hn.ne'⟩,p,r,by rw [f,a],?_⟩
  rw [V,kernelValue,← castSize,← castSize,Nat.sub_add_cancel hn]
  have e : (↑(i+1):ℝ) = (g:ℝ) * num n i := by exact_mod_cast a.symm
  have y : (n:ℝ) = (g:ℝ) * den n i := by exact_mod_cast b.symm
  have dp : 0 < den n i := by omega
  change (g:ℝ)^2/(↑(i+1)*(n:ℝ)) = _
  rw [e,y]
  field_simp

lemma div_bound (n : ℕ) : massV n ≤ ∑ d ∈ n.divisors, hterm d := by
  let s := Finset.range (n-1)
  let part (d : ℕ) := s.filter (fun i => den n i = d)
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
      0 < num n i ∧ num n i < d ∧ i+1 = n/d*num n i ∧ V (n-1) i = 1/((num n i:ℝ)*d) := by
    obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp h
    exact (reduce (n:=n) (i:=i) (Finset.mem_range.mp hi)).2
  have inj : Set.InjOn f ↑(part d) := by
    intro i hi j hj e
    obtain ⟨p,_,a,_⟩ := facts i hi
    obtain ⟨q,_,b,_⟩ := facts j hj
    unfold f at e
    rw [show num n i=num n j by omega] at a
    omega
  let w (i : ℕ) := ((i:ℝ)+1)^(-(1:ℝ)) / (d:ℝ)
  have ss : (part d).image f ⊆ Finset.range (d-1) := by
    intro j hj
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hj
    have x := facts i h
    rw [Finset.mem_range]
    unfold f;omega
  unfold hterm harmonic
  rw [Finset.sum_div]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=w) ss
    (by intros;unfold w;positivity))
  rw [Finset.sum_image inj]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨p,_,_,a⟩ := facts i hi
  rw [a]
  unfold w f
  rw [Nat.cast_sub p, Nat.cast_one,sub_add_cancel,Real.rpow_neg (by positivity),Real.rpow_one,
    one_div,mul_inv,div_eq_mul_inv]

def logB (n : ℕ) := 1 + Real.log n

lemma harmonicUpper {n : ℕ} (hn : 1 ≤ n) : harmonic 1 n ≤ logB n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [logB,harmonic,Finset.sum_range_succ]
  | succ n hn ih =>
    rw [Hstep]
    unfold logB size at *
    have np : 0 < (n:ℝ) := by positivity
    have u := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/(n+1))
    rw [Real.log_div np.ne' (by positivity)] at u
    push_cast
    have e : (n:ℝ)/(n+1)-1 = -(↑n+1:ℝ)⁻¹ := by field_simp;ring
    linarith
#print axioms div_bound
#print axioms harmonicUpper
end Study03

