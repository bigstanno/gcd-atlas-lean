import ANCompare
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

def anPrice (n r g D : ℕ) (a : ℝ) :=
  (1-1/(D:ℝ)^(2*a)) * max (-anGain n r g D a) 0

/-- One common upper price for all losses with this multiplicity,
a common factor g dividing their incoming gcds and a common upper index D. -/
theorem anCharge {D : ℕ} (hn : 4 ≤ n) (ap : 0 < a) (hd : 2 ≤ d)
    (le : d ≤ D) (dv : g ∣ Nat.gcd d n) :
    ((n:ℝ)^a)^4 * max (-afPart (n-1) a d) 0 ≤ anPrice n ((n-1)/d) g D a := by
  have dp : 1 ≤ d := by omega
  have pos : 0 < anRate d a := div_pos (afJPos ap dp) (by positivity)
  have b := anRateCeil hd le ap
  have c := anCompare (n:=n) (r:=(n-1)/d) ap dp le (Nat.gcd_pos_of_pos_left n dp) dv
  rw [mul_max_of_nonneg _ _ (by positivity),mul_neg,mul_zero,anExact hn dp,← mul_neg,
    ← mul_zero (anRate d a),← mul_max_of_nonneg _ _ pos.le,anPrice]
  exact mul_le_mul b (max_le_max (neg_le_neg c) le_rfl) (le_max_right _ _) (pos.le.trans b)

def anKey (n : ℕ) (f : ℕ → ℕ) (d : ℕ) := ((n-1)/d, f d)
def anClass (n : ℕ) (f : ℕ → ℕ) (j : ℕ × ℕ) :=
  (Icc 2 (n-1)).filter fun d => anKey n f d = j

def anBudget (n : ℕ) (a : ℝ) (f : ℕ → ℕ) (D : ℕ × ℕ → ℕ) :=
  ((n:ℝ)^a)^4 * max (-afPart (n-1) a 1) 0 +
    ∑ j ∈ (Icc 2 (n-1)).image (anKey n f),
      ((anClass n f j).card:ℝ) * anPrice n j.1 j.2 (D j) a

/-- The first term is included at its exact value even if it is negative. -/
theorem anCollect (hn : 4 ≤ n) (ap : 0 < a) {f : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    (dv : ∀ d ∈ Icc 2 (n-1), f d ∣ Nat.gcd d n)
    (bd : ∀ d ∈ Icc 2 (n-1), d ≤ D (anKey n f d)) :
    ((n:ℝ)^a)^4 * ahLoss n a ≤ anBudget n a f D := by
  let u (d : ℕ) := ((n:ℝ)^a)^4 * max (-afPart (n-1) a d) 0
  have sp : Icc 1 (n-1) = insert 1 (Icc 2 (n-1)) := by
    ext d
    rw [mem_insert,mem_Icc,mem_Icc]
    omega
  rw [ahLoss,sp,sum_insert (by simp),mul_add,anBudget]
  apply add_le_add le_rfl
  rw [mul_sum]
  change (∑ d ∈ Icc 2 (n-1), u d) ≤ _
  rw [← sum_fiberwise_of_maps_to (g:=anKey n f)
    (t:=(Icc 2 (n-1)).image (anKey n f)) (fun d hd => mem_image_of_mem _ hd) u]
  refine sum_le_sum fun j _ => ?_
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro d hd
  obtain ⟨h,rfl⟩ := mem_filter.mp hd
  exact anCharge hn ap (mem_Icc.mp h).1 (bd d h) (dv d h)

#print axioms anCollect
end Pairing.Work.Growth
