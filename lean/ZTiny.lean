import ZTinyData

noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 4096

/-- A strict upper bound is enough. No subtraction of approximate reals. -/
private theorem zTinyCertified {p n : ℕ} (hn : 4 ≤ n) (cert : zTinyCheck p n) :
    zNull n (Study03.unit3 p) 1 < 8 := by
  let m := n-1
  have hm : 2 ≤ m := by unfold m; omega
  have cast : (2*(p:ℝ))^2 * (Study03.testE true m : ℝ) <
      8 * ((Study03.B:ℝ)^3 * ((m:ℝ)*(m-1))) := by
    change (2*p)^2 * Study03.testE true m < 8 * (Study03.B^3 * (m*(m-1))) at cert
    have r := (Nat.cast_lt (α:=ℝ)).mpr cert
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at r
    exact r
  have bound := (Study03.boundE m).2
  rw [← Study03.scaleE hm] at bound
  have strict := lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (sq_nonneg (2*(p:ℝ)))) cast
  have scale : 0 < (Study03.B:ℝ)^3 * ((m:ℝ)*(m-1)) := by
    have hb : (0:ℝ) < Study03.B := by norm_num [Study03.B]
    have mm : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have md : 0 < (m:ℝ)-1 := by linarith only [mm]
    positivity
  rw [zNullOne,Study03.permutationMean,Study03.averageQ hm,Study03.unit3,one_div,div_inv_eq_mul]
  change Study03.expected m * (2*(p:ℝ))^2 < 8
  apply (mul_lt_mul_iff_right₀ scale).mp
  linarith only [strict]

/-- Checked enumeration of the entire finite rectangle after ordering p ≤ q. -/
private theorem zTinyCases :
    ∀ p : Fin 9, ∀ q : Fin 25, p.val.Prime → q.val.Prime → 3 ≤ p.val →
      p.val ≤ q.val → 2*(p.val*q.val) ≤ 144 →
      (p.val = 3 ∧ q.val = 3) ∨
      (p.val = 3 ∧ q.val = 5) ∨
      (p.val = 3 ∧ q.val = 7) ∨
      (p.val = 3 ∧ q.val = 11) ∨
      (p.val = 3 ∧ q.val = 13) ∨
      (p.val = 3 ∧ q.val = 17) ∨
      (p.val = 3 ∧ q.val = 19) ∨
      (p.val = 3 ∧ q.val = 23) ∨
      (p.val = 5 ∧ q.val = 5) ∨
      (p.val = 5 ∧ q.val = 7) ∨
      (p.val = 5 ∧ q.val = 11) ∨
      (p.val = 5 ∧ q.val = 13) ∨
      (p.val = 7 ∧ q.val = 7) := by
  decide +kernel

theorem zTiny {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p)
    (le : p ≤ q) (small : 2*(p*q) ≤ 144) :
    zNull (2*(p*q)) (Study03.unit3 p) 1 < 8 := by
  have p9 : p < 9 := by
    by_contra! h
    have a := Nat.mul_le_mul h (h.trans le)
    omega
  have q25 : q < 25 := by
    by_contra! h
    have a := Nat.mul_le_mul pg h
    omega
  have cases := zTinyCases ⟨p,p9⟩ ⟨q,q25⟩ hp hq pg le small
  dsimp only at cases
  have hn : 4 ≤ 2*(p*q) := by
    have a := Nat.mul_le_mul pg (pg.trans le)
    omega
  apply zTinyCertified hn
  rcases cases with ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩
  · exact zTiny18
  · exact zTiny30
  · exact zTiny42
  · exact zTiny66
  · exact zTiny78
  · exact zTiny102
  · exact zTiny114
  · exact zTiny138
  · exact zTiny50
  · exact zTiny70
  · exact zTiny110
  · exact zTiny130
  · exact zTiny98

#print axioms zTiny
end Pairing.Work.Growth
