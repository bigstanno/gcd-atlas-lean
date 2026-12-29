import AKMain
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

def alD : ℕ := 1000000000000
def alDigit (t i : ℕ) := Nat.mod (Nat.shiftRight t (56*i)) 72057594037927936

/-- The two integer inequalities encode a closed width-one enclosure. -/
def alOK (m k b t : ℕ) (u v : ℕ → ℕ) : Bool :=
  (List.range m).all fun i => decide (0 < u i ∧ 0 < v i ∧
    (alDigit t i)^b * (v i)^k ≤ alD^b * (u i)^k ∧
    alD^b * (u i)^k ≤ (alDigit t i + 1)^b * (v i)^k)

def alMasked (d t r i : ℕ) := if d ∣ i+1 then alDigit t i + r else 0
def alIntSum (m : ℕ) (g : ℕ → ℕ) := ((List.range m).map g).sum
def alOff (m : ℕ) (g : ℕ → ℕ) := (alIntSum m g)^2 - alIntSum m (fun i => (g i)^2)
def alLower (m d t : ℕ) : ℕ := alOff m (alMasked d t 0)
def alUpper (m d t : ℕ) : ℕ := alOff m (alMasked d t 1)

theorem alRoot {m k b t : ℕ} {u v : ℕ → ℕ} (bp : 0 < b) (ok : alOK m k b t u v = true)
    {i : ℕ} (hi : i < m) :
    (alDigit t i : ℝ) ≤ (alD:ℝ) * ((u i:ℝ)/(v i:ℝ))^((k:ℝ)/b) ∧
    (alD:ℝ) * ((u i:ℝ)/(v i:ℝ))^((k:ℝ)/b) ≤ (alDigit t i:ℝ)+1 := by
  unfold alOK at ok
  obtain ⟨pu,pv,l,h⟩ := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  let y := (alD:ℝ) * ((u i:ℝ)/(v i:ℝ))^((k:ℝ)/b)
  have py : 0 ≤ y := by unfold y; positivity
  have pp : 0 < (v i:ℝ)^k := by positivity
  have eq : y^b * (v i:ℝ)^k = (alD:ℝ)^b * (u i:ℝ)^k := by
    unfold y
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      div_mul_cancel₀ _ (by positivity : (b:ℝ) ≠ 0), Real.rpow_natCast, div_pow,
      mul_assoc,div_mul_cancel₀ _ pp.ne']
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) py bp.ne').mp
    apply (mul_le_mul_iff_left₀ pp).mp
    rw [eq]
    exact_mod_cast l
  · apply (pow_le_pow_iff_left₀ py (by positivity : 0 ≤ (alDigit t i:ℝ)+1) bp.ne').mp
    apply (mul_le_mul_iff_left₀ pp).mp
    rw [eq]
    exact_mod_cast h

private theorem alSumCast (m : ℕ) (g : ℕ → ℕ) :
    (alIntSum m g:ℝ) = ∑ i ∈ range m, (g i:ℝ) := by
  unfold alIntSum
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,sum_range_succ,ih]

private theorem alSumOff (n : ℕ) (f : ℕ → ℝ) :
    ahQ n f = (∑ i ∈ range (n-1), f i)^2 - ∑ i ∈ range (n-1), f i^2 := by
  have off (i j : Fin (n-1)) : Study03.off (fun i j : Fin (n-1) => f i * f j) i j =
      f i * f j - (if i=j then f i ^ 2 else 0) := by
    by_cases h : i=j <;> simp [Study03.off,h,sq]
  rw [ahQFin,aeSum (fun i j : Fin (n-1) => f i * f j)]
  simp only [Study03.total,off,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    ← mul_sum,← sum_mul]
  rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun i => f i ^ 2),sq]

theorem alOffCast (n : ℕ) (g : ℕ → ℕ) :
    (alOff (n-1) g:ℝ) = ahQ n (fun i => (g i:ℝ)) := by
  have eq : ahQ n (fun i => (g i:ℝ)) =
      (alIntSum (n-1) g:ℝ)^2 - (alIntSum (n-1) (fun i => g i ^ 2):ℝ) := by
    simp only [alSumOff,alSumCast,Nat.cast_pow]
  have h := ahQNonneg (n:=n) (f:=fun i => (g i:ℝ)) (fun i => Nat.cast_nonneg _)
  rw [eq,sub_nonneg] at h
  have bound : alIntSum (n-1) (fun i => g i ^ 2) ≤ (alIntSum (n-1) g)^2 := by
    exact_mod_cast h
  rw [alOff,Nat.cast_sub bound,Nat.cast_pow,eq]

private theorem alQMono {n : ℕ} {f g : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ f i) (h : ∀ i, i < n-1 → f i ≤ g i) : ahQ n f ≤ ahQ n g := by
  rw [ahQFin,ahQFin]
  exact sum_le_sum fun k _ =>
    mul_le_mul (h _ k.1.isLt) (h _ k.2.isLt) (hp _) ((hp _).trans (h _ k.1.isLt))

private theorem alQScale (n : ℕ) (f : ℕ → ℝ) :
    (alD:ℝ)^2 * ahQ n f = ahQ n (fun i => (alD:ℝ) * f i) := by
  rw [ahQFin,ahQFin,mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- Bounding each coordinate bounds the entire ordered off-diagonal sum.
Both endpoints use the exact off-diagonal formula for their own digits. -/
theorem alQuad {n k b t : ℕ} {u v : ℕ → ℕ}
    (bp : 0 < b) (ok : alOK (n-1) k b t u v = true) (d : ℕ) :
    let f := fun i => if d ∣ i+1 then ((u i:ℝ)/(v i:ℝ))^((k:ℝ)/b) else 0
    (alLower (n-1) d t:ℝ) ≤ (alD:ℝ)^2 * ahQ n f ∧
      (alD:ℝ)^2 * ahQ n f ≤ (alUpper (n-1) d t:ℝ) := by
  intro f
  rw [alLower,alUpper,alOffCast,alOffCast,alQScale]
  have h (i : ℕ) (hi : i < n-1) :
      (alMasked d t 0 i:ℝ) ≤ (alD:ℝ)*f i ∧ (alD:ℝ)*f i ≤ (alMasked d t 1 i:ℝ) := by
    by_cases hd : d ∣ i+1
    · simpa only [alMasked,f,hd,ite_true,Nat.add_zero,Nat.cast_add,Nat.cast_one] using
        alRoot bp ok hi
    · simp [alMasked,f,hd]
  have hp (i : ℕ) : 0 ≤ (alD:ℝ) * f i := by
    unfold f
    split <;> positivity
  exact ⟨alQMono (fun _ => Nat.cast_nonneg _) (fun i hi => (h i hi).1),
    alQMono hp (fun i hi => (h i hi).2)⟩

#print axioms alRoot
#print axioms alOffCast
#print axioms alQuad
end Pairing.Work.Growth
