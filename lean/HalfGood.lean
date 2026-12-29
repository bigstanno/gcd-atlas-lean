import HalfCap
import HalfWitness
import HalfSigns
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 3200000
lemma witness {n : ℕ} (hn : 145 ≤ n) :
    2*(mult n:ℝ)*unit3 (ell n) ≤ observed (n-1) := by
  by_cases f : n%4=0
  · have ns : ¬special n := by unfold special;omega
    have w := fourCells (show 0<n/4 by omega)
    rw [show 4*(n/4)=n by omega] at w
    simpa [mult,ns,ellFour hn f] using w
  have l := ellOther hn f
  obtain ⟨t,ht⟩ := Nat.minFac_dvd (part n)
  have e : t*ell n = part n := by rw [mul_comm];exact ht.symm
  have tp : 0<t := by
    have := (partB hn).1
    by_contra! h
    rw [show t=0 by omega,zero_mul] at e
    omega
  by_cases s : special n
  · have w := evenCells l tp
    rw [e,show 2*part n=n by simp [part,s];unfold special at s;omega] at w
    norm_num [mult,s]
    exact w
  · have w := oddCells l tp
    rw [e] at w
    simpa [mult,part,s] using w

def T (n : ℕ) := cross (n-1) (V (n-1))
lemma tp {n : ℕ} (hn : 4≤n) : 0<T n := by
  rw [T,cross_eq]
  exact pairPos (by omega) (fun _ _ => mul_pos (kp _ _) (kp _ _))
lemma half (n : ℕ) (hn : 145≤n) (h : special n) : V (n-1) (n/2-1) = e := by
  unfold special at h
  have z : kernel 1 (n/2-1) (n-1) = 1/2 := by
    rw [kernelValue,← castSize,← castSize,Nat.sub_add_cancel (by omega : 1≤n/2),
      Nat.sub_add_cancel (by omega : 1≤n),Nat.gcd_eq_left (show n/2 ∣ n from ⟨2,by omega⟩)]
    have u : (n:ℝ)=2*↑(n/2:ℕ) := by exact_mod_cast (show n=2*(n/2) by omega)
    rw [u]
    have : 0<n/2 := by omega
    field_simp
  rw [V,power,z,one_div,Real.inv_rpow (by norm_num),powS _ (by norm_num),e,one_div]
lemma mass_nn (n : ℕ) : 0 ≤ massV n := Finset.sum_nonneg fun _ _ => (kp _ _).le
lemma Snn {n : ℕ} (hn : 145≤n) : 0 ≤ S n := by
  apply mul_nonneg (by unfold Ls;positivity)
  apply sub_nonneg.mpr
  split
  · rename_i h
    rw [← half n hn h]
    exact Finset.single_le_sum (f:=V (n-1)) (fun _ _ => (kp _ _).le) (Finset.mem_range.mpr (by omega))
  · exact mass_nn n
lemma crossBound {n : ℕ} (hn : 145≤n) :
    T n ≤ massV n ^ 2 - (if special n then 1/8 else 0) := by
  apply sub_le_sub_left
  split
  · rename_i h
    have a := Finset.single_le_sum (f:=fun i => (V (n-1) i)^2) (fun i _ => sq_nonneg _)
      (Finset.mem_range.mpr (by omega : n/2-1 < n-1))
    rwa [half n hn h,eBounds.2.2] at a
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma lsq (n : ℕ) : Ls n ^ 2=(ell n:ℝ)^3 := by rw [Ls,mul_pow,Real.sq_sqrt (by positivity)];ring
def Good (n : ℕ) := 8*(ell n:ℝ)^3*T n < (mult n:ℝ)*((n:ℝ)-2)
lemma suff {n : ℕ} (hn : 145≤n) {x y : ℝ} (hx : S n ≤ x)
    (hy : (if special n then Ls n else 0) ≤ y)
    (g : 8*(x^2+y*x) < (mult n:ℝ)*((n:ℝ)-2)) : Good n := by
  have a := Snn hn
  have b : 0 ≤ Ls n := by unfold Ls;positivity
  have m : (ell n:ℝ)^3*T n ≤ S n ^ 2 + (if special n then Ls n else 0)*S n := by
    rw [← lsq]
    have t := mul_le_mul_of_nonneg_left (crossBound hn) (sq_nonneg (Ls n))
    by_cases h : special n
    · rw [ite_eq_left h] at t ⊢
      have k := mul_le_mul_of_nonneg_right (show 2*e≤1 by linarith [eBounds.2.1]) (mul_nonneg b a)
      unfold S at *
      simp only [ite_eq_left h] at *
      nlinarith only [t,k,congrArg (Ls n ^ 2 * ·) eBounds.2.2]
    · simp only [S,ite_eq_right h,sub_zero,zero_mul,add_zero,mul_pow] at t ⊢
      exact t
  have p : 0≤(if special n then Ls n else 0) := by split <;> linarith
  have q := add_le_add (pow_le_pow_left₀ a hx 2) (mul_le_mul hy hx a (p.trans hy))
  unfold Good
  linarith [m.trans q]
lemma edgeUpper (m : ℕ) : edges s m / m ≤ 2 := by
  apply le_trans _ (mean_upper m)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [edges_eq,Study03.edges_eq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  rw [power]
  apply Real.rpow_le_self_of_le_one (kn _ _).le _ (by norm_num [s])
  rw [kernelValue,div_le_one (mul_pos (sizePos i) (sizePos j)),← castSize,← castSize,sq]
  exact_mod_cast Nat.mul_le_mul (Nat.gcd_le_left _ (Nat.succ_pos _)) (Nat.gcd_le_right _ (Nat.succ_pos _))
lemma goodSign {n : ℕ} (hn : 145≤n) (g : Good n) : expected (n-1) < observed (n-1) := by
  have a := tp (by omega : 4≤n)
  have p : 0 < (n:ℝ)-2 := by
    have : (145:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have q : 0 < (ell n:ℝ) := by exact_mod_cast (show 0<ell n by have := ellB hn;omega)
  unfold expected
  rw [show ((n-1:ℕ):ℝ)-1 = n-2 by rw [Nat.cast_sub (by omega : 1≤n)];push_cast;ring]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (edgeUpper _) (div_pos a p).le) (lt_of_lt_of_le ?_ (witness hn))
  unfold unit3
  unfold Good T at g
  field_simp
  nlinarith only [g]
end Halves
