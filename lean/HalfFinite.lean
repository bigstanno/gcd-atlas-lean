import HalfGood
import HalfRange
import HalfEarly
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 3200000

lemma passGood {n a b : ℕ} (hn : 145≤n) (hb : 0<b)
    (ha : cap n * b ≤ a) (p : passes n a b = true) : Good n := by
  let t := Nat.sqrt (ell n ^ 3) + 1
  let u := if special n then t else 0
  have h : 8*(a^2+u*a*b)<mult n*(n-2)*b^2 := by
    unfold passes at p
    dsimp only at p
    have := of_decide_eq_true p
    by_cases e : special n <;> simpa [u,t,e] using this
  have k : (if special n then Ls n else 0) ≤ (u:ℝ) := by
    unfold u
    split
    · apply le_of_sq_le_sq _ (by positivity)
      rw [lsq]
      exact_mod_cast (show ell n ^3 ≤ t^2 by simpa [t,sq] using (Nat.lt_succ_sqrt (ell n ^3)).le)
    · simp
  have bp : 0<(b:ℝ) := by positivity
  refine suff hn ((capBound hn).trans ((le_div_iff₀ bp).mpr ha)) k ?_
  have z := (Nat.cast_lt (α:=ℝ)).mpr h
  push_cast [Nat.cast_sub (show 2≤n by omega)] at z
  field_simp
  linarith only [z]
lemma cheapGood {n : ℕ} (hn : 145≤n) (p : cheapTest n = true) : Good n := by
  let a := topProd (part n)
  let b := botProd (part n)
  have hb : 0<b := prodPositive _
  have bp : 0<(b:ℝ) := by positivity
  have up : 0<part n := by have := partB hn;omega
  have h := sigmaBound up
  rw [evalProd] at h
  have r : sigma (part n)*b ≤ (a:ℝ) := (le_div_iff₀ bp).mp h
  have le : b≤a := by
    exact_mod_cast (show (b:ℝ)≤a by linarith [mul_le_mul_of_nonneg_right (sigmaOne up) bp.le])
  have w := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (ell n))
  change (if special n then passes n (9*ell n*(a-b)) (2*b) else passes n (3*ell n*(a-b)) b) = true at p
  by_cases sp : special n
  · rw [ite_eq_left sp] at p
    apply passGood hn (by positivity) _ p
    unfold cap
    rw [ite_eq_left sp]
    push_cast [Nat.cast_sub le]
    linarith only [w]
  · rw [ite_eq_right sp] at p
    apply passGood hn hb _ p
    unfold cap
    rw [ite_eq_right sp]
    push_cast [Nat.cast_sub le]
    linarith only [w]
lemma fallbackGood {n : ℕ} (hn : 145≤n) (p : fallback n = true) : Good n := by
  have h : (B:ℝ) * massV n ≤ upper n := by
    unfold massV
    rw [Finset.mul_sum]
    exact (sumB (n-1) (fun i => kernelB i (n-1))).2
  have z := (Nat.cast_lt (α:=ℝ)).mpr (of_decide_eq_true p)
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (mass_nn n)) h 2)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (ell n)) 3)
  have c := mul_le_mul_of_nonneg_left (crossBound hn)
    (show 0≤(ell n:ℝ)^3*(B:ℝ)^2 by positivity)
  unfold Good
  apply (mul_lt_mul_iff_left₀ (show 0<(B:ℝ)^2 by norm_num [B])).mp
  by_cases sp : special n <;> simp only [sp,ite_true,ite_false] at c z <;>
    push_cast [Nat.cast_sub (show 2≤n by omega)] at z <;> nlinarith only [a,c,z]

lemma midGood {n : ℕ} (hn : 145≤n) (hi : n<1000000) (ns : ¬small n) (nr : ¬rev n) : Good n := by
  have h := List.all_eq_true.mp mid_cert n (List.mem_range.mpr hi)
  simp [middle,ns,nr] at h
  exact h.elim (cheapGood hn) (fallbackGood hn)
lemma earlyOK {n : ℕ} (hn : 4≤n) (h : small n ∨ (rev n ∧ n<256)) : verdict n := by
  have b : n<647 := by unfold small at h;omega
  have a := List.all_eq_true.mp early_cert n (List.mem_range.mpr b)
  apply direct_ok n hn
  rcases h with e|⟨r,l⟩
  · simpa [initial,e,hn] using a
  · simpa [initial,r,l,hn] using a
#print axioms midGood
#print axioms earlyOK
end Halves
