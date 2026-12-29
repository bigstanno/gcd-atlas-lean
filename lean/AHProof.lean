import AHProofTable
import AHProofJordan
import AHCert

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem ahLink (d : ℕ) (v : Bool) :
    ahRaw (ahBoxDen d v) = ahCross (ahVec d v) := by
  have eq : ahValue (ahBoxDen d v) = ahVec d v := by
    funext i
    by_cases e : d ∣ i+1
    · simp only [ahValue,ahBoxDen,ahVec,e,ite_true]
    · norm_num [ahValue,ahBoxDen,ahVec,e,Real.zero_rpow]
  rw [ahRaw,eq,ahCross]

/-- Divide the lower bound on the ordered-pair total by 101·100. -/
theorem ahMeanFloor : (1311020611053:ℝ)/5050000000000000 ≤ ahMu := by
  rw [ahMuEq]
  have h := ahCertM
  unfold ahRaw ahValue at h
  unfold ahCross
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

attribute [local irreducible] ahRaw ahCross afPart afJ ahMu ahBoxDen

private theorem ahBudget {d : ℕ} {l u : ℝ}
    (hd : 0 < d) (hl : 0 ≤ l) (hx : l ≤ ahRaw (ahBoxDen d false)) (hy : ahRaw (ahBoxDen d true) ≤ u) :
    afPart 101 (15/16) d ≤ afJ (15/16) d * (u - 1311020611053/5050000000000000*l) := by
  rw [ahLink] at hx hy
  rw [ahPart]
  apply mul_le_mul_of_nonneg_left _ (afJPos (by norm_num) hd).le
  exact sub_le_sub hy (mul_le_mul ahMeanFloor hx hl (by linarith only [ahMeanFloor]))

/-- One-sided term bounds in millionths. A negative bracket reverses the
direction of the needed bound on its Jordan factor. -/
theorem ahComponents :
    afPart 101 (15/16) 1 < 3677/1000000 ∧
    afPart 101 (15/16) 2 < 3249/1000000 ∧
    afPart 101 (15/16) 5 < -3072/1000000 ∧
    afPart 101 (15/16) 7 < -2559/1000000 ∧
    afPart 101 (15/16) 11 < -1848/1000000 := by
  have a := ahBudget (by decide : 0 < 1) (by norm_num) ahCertX1 ahCertY1
  have b := ahBudget (by decide : 0 < 2) (by norm_num) ahCertX2 ahCertY2
  have c := ahBudget (by decide : 0 < 5) (by norm_num) ahCertX5 ahCertY5
  have d := ahBudget (by decide : 0 < 7) (by norm_num) ahCertX7 ahCertY7
  have e := ahBudget (by decide : 0 < 11) (by norm_num) ahCertX11 ahCertY11
  norm_num only [Nat.cast_ofNat,ahUnit] at a b c d e
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [a]
  · linarith only [b,ahJ2]
  · linarith only [c,ahJ5]
  · linarith only [d,ahJ7]
  · linarith only [e,ahJ11]

theorem ahMargins :
    afPart 101 (15/16) 1 + afPart 101 (15/16) 2 + afPart 101 (15/16) 5 +
      afPart 101 (15/16) 7 + afPart 101 (15/16) 11 < -553/1000000 ∧
    afPart 101 (15/16) 1 + afPart 101 (15/16) 5 + afPart 101 (15/16) 7 <
      -1954/1000000 := by
  obtain ⟨a,b,c,d,e⟩ := ahComponents
  constructor <;> linarith only [a,b,c,d,e]

/-- Both proposed partial sums are negative at n=102, a=15/16.
This makes no assertion about the sign of the full divisor sum. -/
theorem ahFailure :
    afPart 101 (15/16) 1 + afPart 101 (15/16) 2 + afPart 101 (15/16) 5 +
      afPart 101 (15/16) 7 + afPart 101 (15/16) 11 < 0 ∧
    afPart 101 (15/16) 1 + afPart 101 (15/16) 5 + afPart 101 (15/16) 7 < 0 :=
  ⟨ahMargins.1.trans (by norm_num), ahMargins.2.trans (by norm_num)⟩

#print axioms ahLink
#print axioms ahMeanFloor
#print axioms ahComponents
#print axioms ahMargins
#print axioms ahFailure
end Pairing.Work.Growth
