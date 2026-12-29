import AABand
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


theorem aaExpansion (l : List ℕ) (b x : ℝ) (h : b ≤ x)
    (active : ∀ d ∈ l, Real.log (d:ℝ) ≤ b) :
    aaH l x = aaH l b + (l.length:ℝ)*(x^2-b^2) -
      2*(x-b)*(l.map fun d : ℕ => Real.log (d:ℝ)).sum := by
  induction l with
  | nil => simp [aaH]
  | cons d l ih =>
    have a := active d (by simp)
    have e := ih fun k hk => active k (List.mem_cons_of_mem _ hk)
    simp only [aaH,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr (a.trans h))] at e ⊢
    rw [e]; ring

/-- For matched counts and first moments, the difference of squared
positive parts is constant once all atoms are active. -/
theorem aaFlat {u v : List ℕ} {b x : ℝ}
    (counts : 136*u.length = v.length)
    (balance : 136*(u.map fun d : ℕ => Real.log (d:ℝ)).sum =
      (v.map fun d : ℕ => Real.log (d:ℝ)).sum)
    (hu : ∀ d ∈ u, Real.log (d:ℝ) ≤ b) (hv : ∀ d ∈ v, Real.log (d:ℝ) ≤ b)
    (h : b ≤ x) : aaDiff u v x = aaDiff u v b := by
  unfold aaDiff
  rw [aaExpansion u b x h hu,aaExpansion v b x h hv,← balance,← counts]
  push_cast
  ring

theorem aaFullTail {u v : List ℕ}
    (pu : ∀ d ∈ u, 0 < d) (pv : ∀ d ∈ v, 0 < d)
    (counts : 136*u.length = v.length)
    (balance : 136*(u.map fun d : ℕ => Real.log (d:ℝ)).sum =
      (v.map fun d : ℕ => Real.log (d:ℝ)).sum)
    (hu : ∀ d ∈ u, d ≤ 2^25) (hv : ∀ d ∈ v, d ≤ 2^25)
    (test : ∀ i : ℕ, 56 ≤ i → i < 200 → aaSum v (i+1) < 136 * aaSum u (i-1)) :
    ∀ x : ℝ, Real.log 128 ≤ x → 0 < aaDiff u v x := by
  intro x lo
  rcases le_total x (200*aaStep) with hi|hi
  · exact aaWindow pu pv test x lo hi
  have bound (d : ℕ) (pos : 0 < d) (cap : d ≤ 2^25) : Real.log (d:ℝ) ≤ 200*aaStep := by
    have l := Real.log_le_log (show (0:ℝ) < d by exact_mod_cast pos)
      (show (d:ℝ) ≤ 2^25 by exact_mod_cast cap)
    rw [Real.log_pow] at l
    push_cast at l
    unfold aaStep
    linarith only [l]
  rw [aaFlat counts balance (fun d h => bound d (pu d h) (hu d h))
    (fun d h => bound d (pv d h) (hv d h)) hi]
  apply aaWindow pu pv test _ _ le_rfl
  rw [show (128:ℝ)=2^7 by norm_num,Real.log_pow]
  unfold aaStep
  push_cast
  linarith only [Real.log_pos (by norm_num : (1:ℝ)<2)]

#print axioms aaExpansion
#print axioms aaFlat
#print axioms aaFullTail
end Pairing.Work.Growth
