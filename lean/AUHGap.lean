import ATStrict
import ADNormalize
import ZLegHalf
import ZAnchor
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {m p q : ℕ} {a : ℝ}

/-- Any leg from a nonmultiple of q to a multiple has denominator divisible by q. -/
private theorem auhLeg {i : ℕ} (hq : q.Prime) (hit : q ∣ m+1)
    (miss : ¬ q ∣ i+1) : q ∣ aaDen i m := by
  have e : aaDen i m * (Nat.gcd (i+1) (m+1))^2 = (i+1)*(m+1) := by
    apply Nat.div_mul_cancel
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have dv : q ∣ aaDen i m * (Nat.gcd (i+1) (m+1))^2 := by
    rw [e]
    exact dvd_mul_of_dvd_right hit _
  exact (hq.dvd_mul.mp dv).resolve_right fun h =>
    miss ((hq.dvd_of_dvd_pow h).trans (Nat.gcd_dvd_left _ _))

/-- No observed root can itself be prime. Three normalized labels divide it. -/
private theorem auhComposite (k : Fin m × Fin m) (hk : k ∈ acPairs m) :
    ¬ (acRoot m k.1 k.2).Prime := by
  intro h
  have hm : 1 < m+1 := by have := k.1.isLt; omega
  have mem : (acRoot m k.1 k.2)^2 ∈ acXs (m+1-1) := by
    rw [Nat.add_sub_cancel]
    exact mem_image.mpr ⟨k,hk,rfl⟩
  obtain ⟨r,x,y,z,eq,_,xy,yz,_,dx,dy,dz⟩ := adNormalize (n:=m+1) hm mem
  have hr : r.Prime := (show acRoot m k.1 k.2 = r by nlinarith) ▸ h
  have d₁ := (Nat.dvd_prime hr).mp dx
  have d₂ := (Nat.dvd_prime hr).mp dy
  have d₃ := (Nat.dvd_prime hr).mp dz
  omega

/-- Outside the q-copy, the observed root is at least 2q. -/
theorem auhGap (hq : q.Prime) (hit : q ∣ m+1)
    (k : Fin m × Fin m) (hk : k ∈ acPairs m)
    (miss : ¬ (q ∣ k.1.val+1 ∧ q ∣ k.2.val+1)) :
    (2*q)^2 ≤ acDen m k.1 k.2 k.1 k.2 := by
  have dv : q ∣ acDen m k.1 k.2 k.1 k.2 := by
    apply dvd_mul_of_dvd_right
    by_cases h : q ∣ k.1.val+1
    · exact dvd_mul_of_dvd_right (auhLeg hq hit (fun t => miss ⟨h,t⟩)) _
    · exact dvd_mul_of_dvd_left (auhLeg hq hit h) _
  have pos := acDenPos m k.1 k.2 k.1 k.2
  rw [acSquareExact] at dv pos ⊢
  apply Nat.pow_le_pow_left
  obtain ⟨d,eq⟩ := hq.dvd_of_dvd_pow dv
  have big : 2 ≤ d := by
    by_contra! small
    interval_cases d
    · simp [eq] at pos
    · rw [mul_one] at eq
      exact auhComposite k hk (eq.symm ▸ hq)
  rw [eq,mul_comm q]
  exact Nat.mul_le_mul_right _ big

private theorem auhPower (a : ℝ) (k : Fin m × Fin m) :
    aeW a k * aeV a k = ((acDen m k.1 k.2 k.1 k.2:ℝ)⁻¹)^a := by
  have pa : 0 < aaAtom k.1 k.2 k.1 k.2 :=
    mul_pos (Study03.kn _ _) (mul_pos (Study03.kn _ _) (Study03.kn _ _))
  have pd : 0 < (acDen m k.1 k.2 k.1 k.2:ℝ) := Nat.cast_pos.mpr (acDenPos _ _ _ _ _)
  have eq := congrArg Real.exp (acAtomPair k.1 k.2 k.1 k.2)
  rw [Real.exp_neg,Real.exp_log pa,Real.exp_log pd] at eq
  rw [← eq,inv_inv,aaAtom,aeW,aeV,Real.mul_rpow (Study03.kn _ _).le
      (mul_pos (Study03.kn _ _) (Study03.kn _ _)).le,Real.mul_rpow (Study03.kn _ _).le
      (Study03.kn _ _).le,Halves.power a,Halves.power a,Halves.power a]

private theorem auhDrop {x y : ℝ} (big : y^2 ≤ x) (py : 0 < y) (ha : 1/2 ≤ a) :
    (x⁻¹)^a ≤ (x⁻¹)^(1/2:ℝ) * (1/y)^(2*(a-1/2)) := by
  have px : 0 < x := lt_of_lt_of_le (by positivity) big
  have h : x⁻¹ ≤ (1/y)^2 := by
    rw [div_pow, one_pow, ← one_div x]
    exact one_div_le_one_div_of_le (by positivity) big
  rw [Real.rpow_mul (by positivity : (0:ℝ) ≤ 1/y),Real.rpow_two]
  calc
    _ = (x⁻¹)^(1/2:ℝ) * (x⁻¹)^(a-1/2) := by
      rw [← Real.rpow_add (by positivity),show (1:ℝ)/2+(a-1/2) = a by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h (sub_nonneg.mpr ha)) (by positivity)

theorem auhWeight (hq : q.Prime) (hit : q ∣ m+1)
    (k : Fin m × Fin m) (hk : k ∈ acPairs m)
    (miss : ¬ (q ∣ k.1.val+1 ∧ q ∣ k.2.val+1)) (ha : 1/2 ≤ a) :
    aeW a k * aeV a k ≤ aeW (1/2) k * aeV (1/2) k * (1/(2*(q:ℝ)))^(2*(a-1/2)) := by
  have big : (2*(q:ℝ))^2 ≤ acDen m k.1 k.2 k.1 k.2 := by exact_mod_cast auhGap hq hit k hk miss
  have qq := hq.pos
  rw [auhPower,auhPower]
  exact auhDrop big (by positivity) ha

#print axioms auhGap
#print axioms auhWeight
end Pairing.Work.Growth
