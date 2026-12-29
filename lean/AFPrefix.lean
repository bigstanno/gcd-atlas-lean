import AEBase

noncomputable section
namespace Pairing.Work.Growth
open Finset
variable {p : ℕ}

/-- Cost of label i+1 in the column for 2p. -/
def afCost (p i : ℕ) : ℝ := ((i:ℝ)+1) / ((Nat.gcd (i+1) (2*p):ℝ)^2)

/-- Reserve p-1 of the saving at the central odd label for the last prefix. -/
private def afPaid (p i : ℕ) : ℝ := afCost p i + if p-1=i then (p:ℝ)-1 else 0

private theorem afPaidOne (pg : 3 ≤ p) (i : ℕ) : afPaid p i ≤ (i:ℝ)+1 := by
  unfold afPaid afCost
  split
  next h =>
    have ip : i+1=p := by omega
    have e : (i:ℝ)+1=p := by exact_mod_cast ip
    have pp : (3:ℝ) ≤ p := by exact_mod_cast pg
    rw [ip,Nat.gcd_eq_left (dvd_mul_left _ _),e]
    have t : (p:ℝ) / (p:ℝ)^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  next =>
    have g : (1:ℝ) ≤ Nat.gcd (i+1) (2*p) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left (2*p) (Nat.succ_pos i)
    rw [add_zero]
    exact div_le_self (by positivity) (one_le_pow₀ g)

private theorem afPaidEven (hp : p.Prime) (pg : 3 ≤ p) (k : ℕ) :
    afPaid p (2*k+1) ≤ (2*(k:ℝ)+2)/4 := by
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have dv : 2 ∣ Nat.gcd (2*k+1+1) (2*p) :=
    Nat.dvd_gcd ⟨k+1,by omega⟩ (dvd_mul_right _ _)
  have g : (2:ℝ) ≤ Nat.gcd (2*k+1+1) (2*p) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (2*p) (by omega)) dv
  rw [afPaid,ite_eq_right (by omega),add_zero,afCost]
  push_cast
  rw [show 2*(k:ℝ)+1+1=2*k+2 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith only [g])

private theorem afPaidPairs (hp : p.Prime) (pg : 3 ≤ p) (u : ℕ) :
    (∑ i ∈ range (2*u), afPaid p i) ≤ (5*(u:ℝ)^2+u)/4 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [show 2*(u+1) = 2*u+1+1 by omega,sum_range_succ,sum_range_succ]
    have a := afPaidOne pg (2*u)
    push_cast at a ⊢
    linarith only [ih,a,afPaidEven hp pg u]

private theorem afPrefixPaid (pg : 3 ≤ p) (r : ℕ) :
    (∑ i ∈ range r, afCost p i) ≤ ∑ i ∈ range r, afPaid p i := by
  have pp : (3:ℝ) ≤ p := by exact_mod_cast pg
  apply sum_le_sum
  intro i _
  unfold afPaid
  split <;> linarith

/-- Every initial segment, including the final odd label, has the same
upper bound on its average cost. The empty prefix is included. -/
theorem afPrefix (hp : p.Prime) (pg : 3 ≤ p) {r : ℕ} (hr : r ≤ 2*p-1) :
    (∑ i ∈ range r, afCost p i) ≤ (r:ℝ)*((5*(p:ℝ)-1)/8) := by
  let u := r/2
  have cases : r = 2*u ∨ r = 2*u+1 := by unfold u; omega
  have z : (0:ℝ) ≤ u := by positivity
  rcases cases with h | h
  · have b : (u:ℝ)+1 ≤ p := by exact_mod_cast (show u+1 ≤ p by omega)
    rw [h]
    refine (afPrefixPaid pg _).trans ((afPaidPairs hp pg u).trans ?_)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left b z,z]
  · have t : (∑ i ∈ range r, afPaid p i) ≤ (5*(u:ℝ)^2+9*u+4)/4 := by
      rw [h,sum_range_succ]
      have a := afPaidOne pg (2*u)
      push_cast at a
      linarith only [afPaidPairs hp pg u,a]
    by_cases e : u+1=p
    · have c : p-1 ∈ range r := mem_range.mpr (by omega)
      unfold afPaid at t
      rw [sum_add_distrib,sum_ite_eq_of_mem _ (p-1) (fun _ => (p:ℝ)-1) c] at t
      have v : (p:ℝ) = u+1 := by exact_mod_cast e.symm
      have b : (2:ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
      have w : (r:ℝ) = 2*u+1 := by exact_mod_cast h
      rw [w,v]
      rw [v] at t
      linarith only [t,b]
    · have b : (u:ℝ)+2 ≤ p := by exact_mod_cast (show u+2 ≤ p by omega)
      refine (afPrefixPaid pg _).trans (t.trans ?_)
      rw [h]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left b z,z,b]

#print axioms afPrefix
end Pairing.Work.Growth
