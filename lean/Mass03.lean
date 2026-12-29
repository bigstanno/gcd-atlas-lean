import Euler03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma mass_nn (n : ℕ) : 0 ≤ massV n :=
  Finset.sum_nonneg (fun _ _ => (kn _ _).le)
lemma logPos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ logB n :=
  le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hn))

lemma massBase {n : ℕ} (hn : 1 ≤ n) :
    massV n ≤ logB n * (sigma n - 1) := by
  have one : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have a := Finset.sum_erase_add _ hterm one
  have b := Finset.sum_erase_add _ reci one
  have h : ∑ d ∈ n.divisors.erase 1, hterm d ≤ logB n * ∑ d ∈ n.divisors.erase 1, reci d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have dp := Nat.le_of_dvd (show 0 < n by omega) (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd))
    rw [hterm,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((Hmono (by omega : d-1 ≤ n)).trans (harmonicUpper hn)) (by positivity)
  rw [show hterm 1 = 0 by simp [hterm,harmonic]] at a
  rw [show reci 1 = 1 by simp [reci]] at b
  unfold sigma
  linarith [div_bound n,congrArg (logB n * ·) b]

lemma massDouble {u : ℕ} (hu : 0 < u) (odd : u%2=1) :
    massV (2*u) ≤ 1/2 + 3/2*logB (2*u)*(sigma u - 1) := by
  let n := 2*u
  have hn : 1 ≤ n := by unfold n;omega
  have one : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have two : 2 ∈ n.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by omega⟩⟩
  let s := (n.divisors.erase 1).erase 2
  have eq (f : ℕ → ℝ) : (∑ d ∈ s, f d) + f 2 + f 1 = ∑ d ∈ n.divisors, f d := by
    rw [show (∑ d ∈ s, f d) + f 2 = _ from Finset.sum_erase_add _ f two,Finset.sum_erase_add _ f one]
  have h : ∑ d ∈ s, hterm d ≤ logB n * ∑ d ∈ s, reci d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have dp := Nat.le_of_dvd (show 0 < n by omega)
      (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)))
    rw [hterm,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((Hmono (by omega : d-1 ≤ n)).trans (harmonicUpper hn)) (by positivity)
  have a := eq hterm
  have b := eq reci
  rw [show hterm 1 = 0 by simp [hterm,harmonic],
    show hterm 2 = 1/2 by norm_num [hterm,harmonic,Finset.sum_range_succ]] at a
  rw [show reci 1 = 1 by simp [reci],show reci 2 = 1/2 by norm_num [reci]] at b
  have l : (∑ d ∈ s, reci d) ≤ 3/2*(sigma u - 1) := by
    have t : sigma n ≤ 3/2*sigma u := sigmaDouble hu odd
    unfold sigma at *
    linarith
  change massV n ≤ 1/2 + 3/2*logB n*(sigma u - 1)
  linarith [div_bound n, mul_le_mul_of_nonneg_left l (by linarith [logPos hn] : 0 ≤ logB n)]

lemma sigma_le {n : ℕ} (hn : 1 ≤ n) : sigma n ≤ logB n := by
  refine le_trans ?_ (harmonicUpper hn)
  have h : n.divisors.image (fun i => i-1) ⊆ Finset.range n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have := Nat.le_of_dvd (by omega : 0 < n) (Nat.dvd_of_mem_divisors hi)
    rw [Finset.mem_range];omega
  have f : Set.InjOn (fun i => i-1) ↑n.divisors := by
    intro i hi j hj e
    have a := Nat.pos_of_mem_divisors hi
    have b := Nat.pos_of_mem_divisors hj
    dsimp at e
    omega
  unfold harmonic
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h (by intros;positivity))
  rw [Finset.sum_image f]
  refine Finset.sum_le_sum fun i hi => ?_
  have ip := Nat.pos_of_mem_divisors hi
  rw [Nat.cast_sub ip,Nat.cast_one,sub_add_cancel,Real.rpow_neg (by positivity),Real.rpow_one]
  exact le_rfl

lemma prodPositive (n : ℕ) : 0 < botProd n := by
  unfold botProd
  apply List.prod_pos
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have m : p ∈ n.primeFactors := by simpa [primesOf] using hp
  have := (Nat.prime_of_mem_primeFactors m).two_le
  omega

lemma evalProd (n : ℕ) : euler n.primeFactors = (topProd n:ℝ)/botProd n := by
  have s : n.primeFactors = (primesOf n).toFinset := by simp [primesOf]
  have nd : (primesOf n).Nodup := List.nodup_dedup _
  have h : euler n.primeFactors =
      ∏ p ∈ n.primeFactors, (p:ℝ) / ↑(p-1:ℕ) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp),Nat.cast_one]
  rw [h,Finset.prod_div_distrib,s, List.prod_toFinset _ nd,List.prod_toFinset _ nd]
  simp [topProd,botProd,List.map_map,Function.comp_def]
#print axioms massBase
#print axioms massDouble
#print axioms evalProd
end Study03
