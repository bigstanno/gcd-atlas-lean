import AULegs
import AURest
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem auDvd (i j : ℕ) : (Nat.gcd (i+1) (j+1))^2 ∣ (i+1)*(j+1) := by
  rw [sq]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem auKernel (i j : ℕ) :
    Arrival.kernel 1 i j = (aaDen i j : ℝ)⁻¹ := by
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel (auDvd i j)
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]


theorem auLegDen (a : ℝ) (k : Fin m × Fin m) :
    aeV a k = ((auLegD k:ℝ)⁻¹)^a := by
  rw [aeV,Halves.power a,Halves.power a,← Real.mul_rpow (Study03.kn _ _).le
    (Study03.kn _ _).le,auKernel,auKernel,auLegD,Nat.cast_mul,mul_inv]

theorem auObsDen (a : ℝ) (k : Fin m × Fin m) :
    aeW a k * aeV a k = ((acDen m k.1 k.2 k.1 k.2:ℝ)⁻¹)^a := by
  rw [auLegDen,aeW,Halves.power a,← Real.mul_rpow (Study03.kn _ _).le
    (by positivity),auKernel,acDen,Nat.cast_mul,mul_inv,auLegD]

private theorem auCap (i j : ℕ) : Arrival.kernel 1 i j ≤ 1 := by
  rw [Study03.kernelValue,div_le_one (mul_pos (Arrival.sizePos i) (Arrival.sizePos j)),
      ← Arrival.castSize,← Arrival.castSize,sq]
  exact_mod_cast Nat.mul_le_mul (Nat.gcd_le_left _ (Nat.succ_pos _))
    (Nat.gcd_le_right _ (Nat.succ_pos _))

theorem auMass (hp : p.Prime) (hq : q.Prime) :
    let m := 2*(p*q)-1
    (∑ k ∈ acPairs m, aeV 1 k) ≤ 256 ∧ atObs (2*(p*q)) 1 ≤ 256 := by
  intro m
  have s : ∑ i : Fin m, Arrival.kernel 1 i m ≤ 16 := by
    refine le_trans (sum_le_sum fun i _ => ?_) (zLegHalf hp hq)
    rw [Halves.power (1/2)]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (Study03.kn i m) (auCap i m) (show (1:ℝ)/2 ≤ 1 by norm_num)
  have leg : (∑ k ∈ acPairs m, aeV 1 k) ≤ 256 := by
    unfold aeV
    rw [aeSum (m:=m) (fun i j => Arrival.kernel 1 i m * Arrival.kernel 1 j m)]
    exact (zIncomingSq _ (fun i => (Study03.kn i m).le) s).trans (by norm_num)
  refine ⟨leg,le_trans ?_ leg⟩
  apply sum_le_sum
  intro k _
  exact mul_le_of_le_one_left (mul_nonneg (Study03.kn _ _).le (Study03.kn _ _).le)
    (auCap _ _)

def auErr (D : ℕ) (b : ℝ) := 256 * (D:ℝ) * ((D:ℝ)/(D+1))^(b-1)

def auV (p q : ℕ) (a : ℝ) :=
  (∑ k ∈ acPairs (2*(p*q)-1), aeV a k) * ((↑(2*p:ℕ)):ℝ)^a

def auS (p q : ℕ) (a : ℝ) :=
  atObs (2*(p*q)) a * ((↑((2*p)^2:ℕ)):ℝ)^a

def auU (p q : ℕ) (a : ℝ) :=
  (∑ k ∈ acPairs (2*(p*q)-1), aeW a k) * (2:ℝ)^a / ((↑(2*(p*q):ℕ):ℝ)-2)

theorem auIncoming (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (lt : p < q) (ha : 1 ≤ a) :
    2 ≤ auV p q a ∧ auV p q a ≤ 2 + auErr (2*p) a := by
  obtain ⟨low,card⟩ := auLegPair hp hq pg lt
  have b := auRemainder _ _ aeV _ (show 0 < 2*p by omega) low auLegDen (auMass hp hq).1 ha
  simpa only [card,Nat.cast_ofNat,auV,auErr] using b

#print axioms auIncoming
#print axioms auMass

end Pairing.Work.Growth
