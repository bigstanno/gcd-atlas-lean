import AEBase

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1000000

/-- Telescoping bound for the logarithmic distance to the new vertex.
Convexity of exp gives the one-step estimate uniformly in the exponent. -/
theorem aeTMoment (m : ℕ) {c : ℝ} (hc : 0 ≤ c) (cu : c ≤ 1) :
    (1-c) * (∑ i : Fin m, Real.exp (c * (abLog m - abLog i))) ≤ (m:ℝ) + 1 := by
  let F (i : ℕ) := (i:ℝ) * Real.exp (c * (abLog m - Real.log i))
  have step (i : ℕ) : (1-c) * Real.exp (c * (abLog m - abLog i)) ≤ F (i+1) - F i := by
    have hi : F i ≤ ((i:ℝ)+c) * Real.exp (c * (abLog m - abLog i)) := by
      by_cases zi : i = 0
      · subst i
        simp only [F, Nat.cast_zero, zero_mul, zero_add]
        positivity
      have pi : 0 < (i:ℝ) := by positivity
      let t := abLog i - Real.log i
      have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (0:ℝ)) hc
        (sub_nonneg.mpr cu) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
      have et : Real.exp t = ((i:ℝ)+1) / i := by
        unfold t abLog
        rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log pi, Nat.cast_succ]
      rw [et] at h
      have low : (i:ℝ) * Real.exp (c * t) ≤ (i:ℝ)+c := by
        refine (mul_le_mul_of_nonneg_left h pi.le).trans_eq ?_
        field_simp
        ring
      have e : Real.exp (c * (abLog m - Real.log i)) =
          Real.exp (c*t) * Real.exp (c*(abLog m - abLog i)) := by
        rw [← Real.exp_add]
        congr 1
        unfold t
        ring
      unfold F
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right low (Real.exp_pos _).le
    have fi : F (i+1) = ((i:ℝ)+1)*Real.exp (c * (abLog m - abLog i)) := by
      unfold F abLog
      rw [Nat.cast_succ]
    linarith only [hi, fi]
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.exp (c * (abLog m - abLog i))), mul_sum]
  calc
    _ ≤ ∑ i ∈ range (m+1), (1-c) * Real.exp (c * (abLog m - abLog i)) := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr cu) (Real.exp_pos _).le)
    _ ≤ ∑ i ∈ range (m+1), (F (i+1) - F i) := sum_le_sum fun i _ => step i
    _ = _ := by rw [sum_range_sub]; simp [F, abLog]

theorem aeTHalf {m : ℕ} (hm : 17 ≤ m) :
    (∑ i : Fin m, Real.exp ((abLog m - abLog i) / 2)) ≤ 3 * (m:ℝ) := by
  have h := aeTMoment m (c := 1/2) (by norm_num) (by norm_num)
  simp_rw [show ∀ x : ℝ, 1/2*x = x/2 by intro x; ring] at h
  linarith [show (17:ℝ) ≤ m by exact_mod_cast hm]

theorem aeTQuarter {m : ℕ} (hm : 17 ≤ m) :
    (∑ i : Fin m, Real.exp (3 * (abLog m - abLog i) / 4)) ≤ 5 * (m:ℝ) := by
  have h := aeTMoment m (c := 3/4) (by norm_num) (by norm_num)
  simp_rw [show ∀ x : ℝ, 3/4*x = 3*x/4 by intro x; ring] at h
  linarith [show (17:ℝ) ≤ m by exact_mod_cast hm]

#print axioms aeTMoment
#print axioms aeTHalf
#print axioms aeTQuarter

/-- Every proper divisor of 2pq contributes at most m, and coincident
primes only shorten the list of possible divisors. -/
theorem aeLeg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    (∑ i : Fin m, Real.exp (3 * abG i m / 4)) ≤ 7 * (m:ℝ) := by
  intro m
  have mp : m+1 = 2*(p*q) := Nat.sub_add_cancel (by
    have hq' : 3 ≤ q := pg.trans le
    exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  let L := [1,2,p,2*p,q,2*q,p*q]
  let S := L.toFinset
  have cs : S.card ≤ 7 := List.toFinset_card_le L
  have cover {d : ℕ} (dvd : d ∣ 2*(p*q)) : d ∈ insert (2*(p*q)) S := by
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp dvd
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hb
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl|rfl <;>
      rcases (Nat.dvd_prime hp).mp hu with rfl|rfl <;>
      rcases (Nat.dvd_prime hq).mp hv with rfl|rfl <;> simp [S,L]
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.exp (3 * abG i m / 4))]
  calc
    _ ≤ ∑ i ∈ range m, ∑ d ∈ S, (d:ℝ)*abHit d i := by
      apply sum_le_sum
      intro i hi
      let g := Nat.gcd (i+1) (m+1)
      have dg : g ∣ i+1 := Nat.gcd_dvd_left _ _
      have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      have hg : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
      have gm : g < 2*(p*q) := by
        have ht := Nat.le_of_dvd (by omega) dg
        have hi' := mem_range.mp hi
        omega
      have gs : g ∈ S :=
        (mem_insert.mp (cover (show g ∣ 2*(p*q) by rw [← mp]; exact Nat.gcd_dvd_right _ _))).resolve_left gm.ne
      calc
        _ ≤ Real.exp (Real.log g) := by
          apply Real.exp_le_exp.mpr
          change 3 * Real.log g / 4 ≤ Real.log g
          linarith [Real.log_nonneg hg]
        _ = (g:ℝ) * abHit g i := by
          rw [Real.exp_log (by positivity)]
          simp [abHit, dg]
        _ ≤ _ := single_le_sum (f := fun d : ℕ => (d:ℝ) * abHit d i)
          (fun d _ => by unfold abHit; split <;> positivity) gs
    _ = ∑ d ∈ S, ∑ i ∈ range m, (d:ℝ)*abHit d i := sum_comm
    _ ≤ ∑ _d ∈ S, (m:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [← mul_sum, abHits]
      exact_mod_cast Nat.mul_div_le m d
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cs) (by positivity)

#print axioms aeLeg
end Pairing.Work.Growth
