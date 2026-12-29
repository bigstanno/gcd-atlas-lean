import ATRDef
import ATNNull
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
variable {n p : ℕ}

/-- Lower weights in hundredths. Denominators above five may be discarded.
The exact fourth-power check below certifies every individual entry. -/
private def atsF (n i : ℕ) : ℕ :=
  match (i+1) / Nat.gcd (i+1) n with
  | 1 => 100
  | 2 => 59
  | 3 => 43
  | 4 => 35
  | 5 => 29
  | _ => 0

private def atsE (n i : ℕ) := if 2 ∣ i+1 then atsF n i else 0

private def atsQ (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (n-1), ∑ j ∈ range (n-1), if i=j then 0 else f i * f j

private def atsMix (n : ℕ) := 100*atsQ n (atsF n) + 68*atsQ n (atsE n)

private theorem atsFBound
    (h : ∀ i : Fin (n-1), atsF n i ^ 4 * (i.val+1)^3 ≤ 100^4 * Nat.gcd (i.val+1) n ^ 3)
    (i : ℕ) (hi : i ∈ range (n-1)) :
    (atsF n i:ℝ) / 100 ≤ atrF n i := by
  unfold atrF
  apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ (atsF n i:ℝ)/100)
    (by positivity : 0 ≤ ((Nat.gcd (i+1) n:ℝ)/((i:ℝ)+1))^(3/4:ℝ))
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity),
    show (3/4:ℝ)*(↑(4:ℕ):ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,div_pow,div_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((100:ℝ)^4)]
  exact_mod_cast h ⟨i,mem_range.mp hi⟩

private theorem atsQBound (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ i ∈ range (n-1), (f i:ℝ) / 100 ≤ g i) :
    (atsQ n f : ℝ) ≤ 10000 * ahQ n g := by
  unfold atsQ ahQ Study03.pairs
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  by_cases eq : i=j
  · simp [eq]
  rw [ite_eq_right eq,ite_eq_right eq,Nat.cast_mul]
  have u := mul_le_mul (h i hi) (h j hj) (by positivity)
    (le_trans (by positivity) (h i hi))
  linarith only [u]

private theorem atsCmp
    (h : ∀ i : Fin (n-1), atsF n i ^ 4 * (i.val+1)^3 ≤ 100^4 * Nat.gcd (i.val+1) n ^ 3)
    (t : 2180000000^4 * n^3 ≤ (687*atsMix n)^4) :
    let u := (n:ℝ)^(1/4:ℝ)
    (109/5)*u^3 ≤ (687/100)*(ahQ n (atrF n) + 68/100*ahQ n (atrE n)) := by
  intro u
  have b : (2180000000:ℝ)*u^3 ≤ 687*(atsMix n:ℝ) := by
    have nn : 0 ≤ u := by unfold u; positivity
    apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 2180000000*u^3)
      (by positivity : (0:ℝ) ≤ 687*(atsMix n:ℝ)) (by decide : (4:ℕ) ≠ 0)).mp
    have root : u^4 = n := by
      unfold u
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
    rw [mul_pow,← pow_mul u,mul_comm (3:ℕ) 4,pow_mul u,root]
    exact_mod_cast t
  have f := atsQBound (atsF n) (atrF n) (atsFBound h)
  have e := atsQBound (n:=n) (atsE n) (atrE n) (by
    intro i hi
    unfold atsE atrE
    split
    · exact atsFBound h i hi
    · norm_num)
  unfold atsMix at b
  push_cast at b
  linarith only [b,f,e]

theorem atsEndpoints (hp : p.Prime) (pg : 3 ≤ p) (sm : p < 11) :
    let u := (↑(2*p:ℕ):ℝ)^(1/4:ℝ)
    (109/5)*u^3 ≤ (687/100)*(ahQ (2*p) (atrF (2*p)) + 68/100*ahQ (2*p) (atrE (2*p))) := by
  have pos : p = 3 ∨ p = 5 ∨ p = 7 := by
    revert hp
    interval_cases p <;> decide +kernel
  rcases pos with rfl|rfl|rfl
  all_goals exact atsCmp (by decide +kernel) (by decide +kernel)

#print axioms atsEndpoints
end Pairing.Work.Growth
