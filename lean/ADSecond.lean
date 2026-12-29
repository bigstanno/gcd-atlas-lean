import ADTiny
import ADLarge
import ADGap
import ADObserved
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1400000
variable {p q t : ℕ}

theorem adPositive (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (lo : 2*p < t)
    (null : let m := 2*(p*q)-1
      ∀ a : ℕ, 2 ≤ a → Study03.total (m:=m) (fun i j =>
        max (Real.log (((t:ℝ)^2 / a) / ((aaDen i m : ℝ) * aaDen j m))) 0) <
        (((m:ℝ)-1) * (8 * Real.log ((t:ℝ)/(2*p)))) / a) :
    0 < aaG (2*(p*q)-1) (Real.log ((t:ℝ)^2)) := by
  have big := Nat.mul_le_mul pg (pg.trans le)
  have tr : 2*(p:ℝ) < t := by exact_mod_cast lo
  have l : 0 < Real.log ((t:ℝ)/(2*p)) :=
    Real.log_pos ((one_lt_div (by positivity : (0:ℝ) < 2*p)).mpr tr)
  refine adGap (L:=8 * Real.log ((t:ℝ)/(2*p))) (by omega) (by omega) (by positivity) ?_ null
  rw [← mul_assoc,show (2:ℝ)*8=16 by norm_num]
  exact adObserved hp hq pg le lo

theorem adSecondPos (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    0 < aaG (2*(p*q)-1) (Real.log ((adNext p q : ℝ)^2)) := by
  apply adPositive hp hq pg le (adBounds pg le).1
  rcases lt_or_ge q 11 with small|big
  · exact adTiny hp hq pg le small
  · exact adLarge hp hq pg le big

/-- The first two observed squares and the strict integer comparison at the second. -/
theorem adSecond (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    let d := (adNext p q)^2
    acFirstTwo m ((2*p)^2) d ∧ acDenom m d < acNum m d ∧
      0 < aaG m (Real.log d) := by
  intro m d
  have big := Nat.mul_le_mul pg (pg.trans le)
  have pos : 0 < aaG m (Real.log d) := by
    unfold d m
    rw [Nat.cast_pow]
    exact adSecondPos hp hq pg le
  have dp := acXsPos (adOrder hp hq pg le).2.1
  exact ⟨adOrder hp hq pg le,(acPos (m:=m) (by unfold m; omega) dp).mp pos,pos⟩

#print axioms adPositive
#print axioms adSecondPos
#print axioms adSecond
end Pairing.Work.Growth
