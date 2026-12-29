import ABMinimum

noncomputable section
namespace Pairing.Work.Growth
open Equiv Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {m d : ℕ}

/-- The old edge uses labels i,j. The shuffled links use k,l. All four are zero-based. -/
def acDen (m i j k l : ℕ) : ℕ := aaDen i j * (aaDen k m * aaDen l m)

private theorem acDvd (i j : ℕ) : (Nat.gcd (i+1) (j+1))^2 ∣ (i+1)*(j+1) := by
  rw [sq]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem acEdgePos (i j : ℕ) : 0 < aaDen i j := by
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  exact Nat.div_pos (Nat.le_of_dvd (by positivity) (acDvd i j)) (by positivity)

theorem acDenPos (m i j k l : ℕ) : 0 < acDen m i j k l :=
  Nat.mul_pos (acEdgePos i j) (Nat.mul_pos (acEdgePos k m) (acEdgePos l m))

private theorem acKernel (i j : ℕ) :
    Arrival.kernel 1 i j = (aaDen i j : ℝ)⁻¹ := by
  have eq : (aaDen i j : ℝ) * (Nat.gcd (i+1) (j+1) : ℝ)^2 =
      (↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel (acDvd i j)
  have pos := Nat.gcd_pos_of_pos_left (j+1) (Nat.succ_pos i)
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,← eq,
    mul_comm (aaDen i j : ℝ),← div_div,div_self (by positivity),one_div]

theorem acAtomLog (σ : Perm (Fin m)) (i j : Fin m) :
    -Real.log (zAtom σ i j) = Real.log (acDen m i j (σ i) (σ j) : ℝ) := by
  rw [zAtom, acKernel, acKernel, acKernel, acDen]
  simp only [Nat.cast_mul, ← mul_inv, Real.log_inv, neg_neg]

/-- A product on ordered pairs, using 1 on the omitted diagonal. -/
def acProd (f : Fin m → Fin m → ℕ) : ℕ :=
  ∏ i, ∏ j, if i = j then 1 else f i j

def acCell (m d : ℕ) (i j k l : Fin m) : ℕ := max d (acDen m i j k l)

def acNum (m d : ℕ) : ℕ := (acProd (fun i j => acCell m d i j i j))^(m*(m-1))
def acDenom (m d : ℕ) : ℕ := acProd (fun i j => acProd (acCell m d i j))

private theorem acCellPos (m d : ℕ) (i j k l : Fin m) : 0 < acCell m d i j k l :=
  lt_of_lt_of_le (acDenPos _ _ _ _ _) (le_max_right _ _)

private theorem acProdPos {f : Fin m → Fin m → ℕ} (hf : ∀ i j, 0 < f i j) :
    0 < acProd f := by
  unfold acProd
  exact prod_pos fun i _ => prod_pos fun j _ => by split <;> [exact Nat.zero_lt_one; exact hf i j]

theorem acNumPos (m d : ℕ) : 0 < acNum m d :=
  pow_pos (acProdPos fun i j => acCellPos _ _ i j i j) _

theorem acDenomPos (m d : ℕ) : 0 < acDenom m d :=
  acProdPos fun i j => acProdPos (acCellPos m d i j)

private theorem acOneProd {α : Type} [Fintype α] (f : α → ℕ) (hf : ∀ i, 0 < f i) :
    Real.log (↑(∏ i, f i) : ℝ) = ∑ i, Real.log (f i : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hf i)).ne')]

private theorem acLogProd (f : Fin m → Fin m → ℕ) (hf : ∀ i j, 0 < f i j) :
    Real.log (acProd f : ℝ) = Study03.total (fun i j => Real.log (f i j : ℝ)) := by
  have hp (i j : Fin m) : 0 < (if i=j then (1:ℕ) else f i j) := by
    split <;> [exact Nat.zero_lt_one; exact hf i j]
  rw [acProd, acOneProd _ (fun i => prod_pos fun j _ => hp i j)]
  unfold Study03.total
  refine sum_congr rfl fun i _ => ?_
  rw [acOneProd _ (hp i)]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [Study03.off,h]

/-- Shuffling preserves the total log denominator before truncation. -/
private def acRaw (m : ℕ) : ℝ :=
  Study03.total (m:=m) (fun i j => Real.log (aaDen i j : ℝ)) +
  Study03.total (m:=m) (fun i j => Real.log ((↑(aaDen i m * aaDen j m : ℕ)) : ℝ))

private theorem acRawEq (σ : Perm (Fin m)) :
    acRaw m = Study03.total (fun i j => Real.log (acDen m i j (σ i) (σ j) : ℝ)) := by
  rw [acRaw, ← Study03.reindex
    (fun i j => Real.log (↑(aaDen i m * aaDen j m : ℕ) : ℝ)) σ]
  unfold Study03.total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [Study03.off,e]
  · simp only [Study03.off,ite_eq_right e,ite_eq_right (σ.injective.ne e)]
    rw [acDen, Nat.cast_mul (aaDen i j) (aaDen (σ i) m * aaDen (σ j) m),Real.log_mul (Nat.cast_pos.mpr (acEdgePos _ _)).ne'
      (Nat.cast_pos.mpr (Nat.mul_pos (acEdgePos _ _) (acEdgePos _ _))).ne']

private theorem acOne (hd : 0 < d) (σ : Perm (Fin m)) :
    aaOne σ (Real.log d) = Study03.total (fun i j =>
      Real.log (acCell m d i j (σ i) (σ j) : ℝ)) - acRaw m := by
  rw [acRawEq σ]
  unfold aaOne Study03.total
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [Study03.off,e]
  simp only [Study03.off,ite_eq_right e,acAtomLog,acCell]
  let D := acDen m i j (σ i) (σ j)
  have hp : 0 < D := acDenPos _ _ _ _ _
  rcases le_total d D with h|h
  · have hi := Real.log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr h)
    rw [max_eq_right (sub_nonpos.mpr hi),max_eq_right h,sub_self]
  · have hi := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)
    rw [max_eq_left (sub_nonneg.mpr hi),max_eq_left h]


private theorem acPairPos {m : ℕ} (hm : 2 ≤ m) : 0 < (m:ℝ) * ((m:ℝ)-1) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact mul_pos (by linarith) (by linarith)

/-- The sign of the real hinge difference reduces to one comparison of
two integers, with neither permutations nor logs in those integers. -/
theorem acLogRatio (hm : 2 ≤ m) (hd : 0 < d) :
    ((m:ℝ) * ((m:ℝ)-1)) * aaG m (Real.log d) =
      Real.log (acNum m d : ℝ) - Real.log (acDenom m d : ℝ) := by
  let f := fun i j k l => Real.log (acCell m d i j k l : ℝ)
  have eq : aaG m (Real.log d) =
      Study03.total (fun i j => f i j i j) -
        Study03.total (fun i j => Study03.total (f i j)) / ((m:ℝ) * ((m:ℝ)-1)) := by
    rw [aaG, ← zPairTable hm f]
    simp_rw [acOne hd]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,sub_div]
    have h : (Fintype.card (Perm (Fin m)):ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ h]
    change Study03.total (fun i j => f i j i j) - acRaw m - _ = _
    dsimp only [f]
    ring
  have top : Real.log (acNum m d : ℝ) =
      ((m:ℝ) * ((m:ℝ)-1)) * Study03.total (fun i j => f i j i j) := by
    rw [acNum, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
      Nat.cast_one, acLogProd _ (fun i j => acCellPos m d i j i j)]
  have bot : Real.log (acDenom m d : ℝ) =
      Study03.total (fun i j => Study03.total (f i j)) := by
    rw [acDenom, acLogProd _ (fun i j => acProdPos (acCellPos m d i j))]
    exact congrArg (Study03.total (m:=m)) (funext fun i =>
      funext fun j => acLogProd _ (acCellPos m d i j))
  rw [eq,top,bot,mul_sub,mul_div_cancel₀ _ (acPairPos hm).ne']

theorem acNeg (hm : 2 ≤ m) (hd : 0 < d) :
    aaG m (Real.log d) < 0 ↔ acNum m d < acDenom m d := by
  rw [← mul_lt_mul_iff_right₀ (acPairPos hm), mul_zero, acLogRatio hm hd, sub_neg,
    Real.log_lt_log_iff (Nat.cast_pos.mpr (acNumPos m d)) (Nat.cast_pos.mpr (acDenomPos m d)),
    Nat.cast_lt]

theorem acPos (hm : 2 ≤ m) (hd : 0 < d) :
    0 < aaG m (Real.log d) ↔ acDenom m d < acNum m d := by
  rw [← mul_lt_mul_iff_right₀ (acPairPos hm), mul_zero, acLogRatio hm hd, sub_pos,
    Real.log_lt_log_iff (Nat.cast_pos.mpr (acDenomPos m d)) (Nat.cast_pos.mpr (acNumPos m d)),
    Nat.cast_lt]

#print axioms acDenPos
#print axioms acAtomLog
#print axioms acNumPos
#print axioms acDenomPos
#print axioms acLogRatio
#print axioms acNeg
#print axioms acPos
end Pairing.Work.Growth

