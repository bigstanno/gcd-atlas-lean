import ADSecond
import ADTinyBand
import ADMiddle
import ADFirst
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1600000
variable {p q t : ℕ}
attribute [local irreducible] aaG

theorem adIntegerBand (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (lo : min (adNext p q) (3*p) ≤ t) (hi : t ≤ 4*p) :
    0 < aaG (2*(p*q)-1) (Real.log ((t:ℝ)^2)) := by
  have h := (adBounds pg le).1
  apply adPositive hp hq pg le (by omega)
  rcases lt_or_ge q 11 with small|big
  · exact adTinyBand hp hq pg le small lo hi
  · exact adBandLarge hp hq pg le big lo hi

/-- Positivity holds on the entire real interval, including the shuffled knots. -/
theorem adBand (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {x : ℝ} (lo : Real.log ((↑(min (adNext p q) (3*p)) : ℝ)^2) ≤ x)
    (hi : x ≤ Real.log ((↑(4*p:ℕ):ℝ)^2)) : 0 < aaG (2*(p*q)-1) x := by
  let u := min (adNext p q) (3*p)
  have eu : u ≤ 4*p := by unfold u; omega
  have up : 0 < u := by have h := (adBounds pg le).1; unfold u; omega
  have left := adIntegerBand hp hq pg le (le_refl u) eu
  have right := adIntegerBand hp hq pg le eu le_rfl
  rcases lo.eq_or_lt with h|l
  · rw [← h]; exact left
  rcases hi.eq_or_lt with h|r
  · rw [h]; exact right
  apply acStrictMiddle l r left.le right.le (.inl left)
  intro y hy ly yr
  obtain ⟨d,hd,rfl⟩ := acFromX.mp hy
  have dp := acXsPos hd
  have lb : u^2 < d := by
    have g := (Real.log_lt_log_iff (show 0 < (u:ℝ)^2 by positivity)
      (show 0 < (d:ℝ) by positivity)).mp ly
    exact_mod_cast g
  have ub : d < (4*p)^2 := by
    have g := (Real.log_lt_log_iff (show 0 < (d:ℝ) by positivity)
      (show 0 < (↑(4*p:ℕ):ℝ)^2 by positivity)).mp yr
    exact_mod_cast g
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hd
  let s := acRoot (2*(p*q)-1) i j
  have us : u ≤ s := le_of_not_gt fun h => lb.not_ge (Nat.pow_le_pow_left h.le 2)
  have su : s ≤ 4*p := le_of_not_gt fun h => ub.not_ge (Nat.pow_le_pow_left h.le 2)
  rw [Nat.cast_pow]
  exact adIntegerBand hp hq pg le us su

theorem adWindow (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    {x : ℝ} (lo : Real.log (9*(p:ℝ)^2) ≤ x)
    (hi : x ≤ Real.log (16*(p:ℝ)^2)) : 0 < aaG (2*(p*q)-1) x := by
  apply adBand hp hq pg le
  · refine le_trans ?_ lo
    have up : 0 < min (adNext p q) (3*p) := by have h := (adBounds pg le).1; omega
    apply Real.log_le_log (by positivity)
    rw [show 9*(p:ℝ)^2 = (↑(3*p:ℕ):ℝ)^2 by push_cast; ring]
    exact_mod_cast Nat.pow_le_pow_left (min_le_right (adNext p q) (3*p)) 2
  · rw [show (↑(4*p:ℕ):ℝ)^2 = 16*(p:ℝ)^2 by push_cast; ring]
    exact hi

/-- One strict crossing and no other zero between the first square and 16 p². -/
theorem adEarly (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    let a := Real.log (4*(p:ℝ)^2)
    let b := Real.log ((adNext p q : ℝ)^2)
    let c := Real.log (16*(p:ℝ)^2)
    ∃ u : ℝ, a < u ∧ u < b ∧ u < Real.log (9*(p:ℝ)^2) ∧ aaG m u = 0 ∧
      (∀ x, a ≤ x → x < u → aaG m x < 0) ∧
      (∀ x, u < x → x ≤ c → 0 < aaG m x) := by
  intro m a b c
  obtain ⟨u,au,ub,zu,neg,pos⟩ := adFirst hp hq pg le (adSecondPos hp hq pg le)
  have sa : a = Real.log ((2*(p:ℝ))^2) := by unfold a; ring_nf
  have sc : c = Real.log ((↑(4*p:ℕ):ℝ)^2) := by unfold c; push_cast; ring_nf
  have uc : u < c := by
    rw [sc]
    have h := (adBounds pg le).1
    have w : 0 < adNext p q := by omega
    refine ub.trans_le (Real.log_le_log (by positivity) ?_)
    exact_mod_cast Nat.pow_le_pow_left (adBounds pg le).2 2
  refine ⟨u,sa.symm ▸ au,ub,?_,zu,?_,?_⟩
  · exact lt_of_not_ge fun h => (adWindow hp hq pg le h uc.le).ne' zu
  · rw [sa]
    exact neg
  · intro x ux xc
    by_cases y : x ≤ b
    · exact pos x ux y
    · rw [sc] at xc
      apply adBand hp hq pg le _ xc
      apply le_trans _ (le_of_not_ge y)
      have up : 0 < min (adNext p q) (3*p) := by have := (adBounds pg le).1; omega
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_le_pow_left (min_le_left (adNext p q) (3*p)) 2

#print axioms adIntegerBand
#print axioms adBand
#print axioms adWindow
#print axioms adEarly
end Pairing.Work.Growth
