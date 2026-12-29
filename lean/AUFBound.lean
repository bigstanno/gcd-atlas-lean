import AUFCount
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n i j q : ℕ} {a : ℝ}

/-- A common lower bound, valid for every graph of size at least six.
Both the independent baseline and the actual triangles have M terms
after accounting for the single average in the independent baseline. -/
theorem aufBoth (hn : 6 ≤ n) (ha : 0 ≤ a) :
    (n:ℝ)^(2-6*a) / 2 ≤ atNull n a ∧ (n:ℝ)^(2-6*a) / 2 ≤ atObs n a := by
  let S := acPairs (n-1)
  let x := (n:ℝ)^(-(2*a))
  have nr : (6:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have xp : 0 ≤ x := by unfold x; positivity
  have c : (n:ℝ)^2/2 ≤ S.card := by
    rw [aeCard,Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    nlinarith
  have t : (n:ℝ)^(2-6*a) / 2 ≤ (S.card:ℝ) * x * (x*x) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right c xp) (mul_nonneg xp xp))
    unfold x
    rw [← Real.rpow_two,div_mul_eq_mul_div,div_mul_eq_mul_div,← Real.rpow_add np,
      ← Real.rpow_add np,← Real.rpow_add np]
    ring_nf
  have m : n-1 < n := by omega
  have w (k : Fin (n-1) × Fin (n-1)) : x ≤ aeW a k :=
    (aufKernel ha (k.1.isLt.trans m) (k.2.isLt.trans m)).1
  have v (k : Fin (n-1) × Fin (n-1)) : x*x ≤ aeV a k := by
    have b := (aufKernel ha (k.1.isLt.trans m) m).1
    exact mul_le_mul b (aufKernel ha (k.2.isLt.trans m) m).1 xp (xp.trans b)
  constructor
  · have W : (S.card:ℝ)*x ≤ ∑ k ∈ S, aeW a k := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s:=S) (fun k _ => w k))
    have V : x*x ≤ aeAvg S (aeV a) := by
      have sne : S.Nonempty := aeNE (by omega : 2 ≤ n-1)
      exact (aeConst sne (x*x)).symm.le.trans (aeMono (fun k _ => v k))
    exact t.trans (mul_le_mul W V (mul_nonneg xp xp)
      ((mul_nonneg (Nat.cast_nonneg _) xp).trans W))
  · apply t.trans
    rw [mul_assoc,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun k _ => mul_le_mul (w k) (v k)
      (mul_nonneg xp xp) (xp.trans (w k)))

theorem aufDivide (hq : 0 < q) (ha : 0 ≤ a) {D : ℝ}
    (hd : (↑(6*q:ℕ):ℝ)^(2-6*a) / 2 ≤ D) :
    0 ≤ aufRetained q a / D ∧ aufRetained q a / D ≤ 20*(↑(6*q:ℕ):ℝ)^(6*a-1) := by
  let n := (↑(6*q:ℕ):ℝ)
  have np : 0 < n := by unfold n; positivity
  have dp : 0 < D := lt_of_lt_of_le (by positivity) hd
  have h := aufMass hq ha
  refine ⟨div_nonneg h.1 dp.le,(div_le_iff₀ dp).mpr (h.2.trans ?_)⟩
  apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd (by positivity))
  change 10*n = 20*n^(6*a-1)*(n^(2-6*a)/2)
  rw [← mul_div_assoc,mul_assoc,← Real.rpow_add np,show 6*a-1+(2-6*a)=1 by ring,Real.rpow_one]
  ring

theorem aufBound (hq : 0 < q) (ha : 0 ≤ a) :
    let n := 6*q
    (0 ≤ aufRetained q a / atNull n a ∧
      aufRetained q a / atNull n a ≤ 20*(n:ℝ)^(6*a-1)) ∧
    (0 ≤ aufRetained q a / atObs n a ∧
      aufRetained q a / atObs n a ≤ 20*(n:ℝ)^(6*a-1)) := by
  have t := aufBoth (show 6 ≤ 6*q by omega) ha
  exact ⟨aufDivide hq ha t.1,aufDivide hq ha t.2⟩

#print axioms aufBoth
#print axioms aufDivide
#print axioms aufBound
end Pairing.Work.Growth
