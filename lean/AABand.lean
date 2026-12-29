import AABox
import AASum
noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


theorem aaBand {i : ℕ} {x : ℝ} (l : List ℕ) (pos : ∀ d ∈ l, 0 < d)
    (lo : i*aaStep ≤ x) (hi : x ≤ (i+1:ℝ)*aaStep) :
    (aaSum l (i-1):ℝ)*aaStep^2 ≤ aaH l x ∧
    aaH l x ≤ (aaSum l (i+1):ℝ)*aaStep^2 := by
  induction l with
  | nil => simp [aaH,aaSum]
  | cons d l ih =>
    have p := aaBox (pos d (by simp)) lo hi
    have r := ih fun k hk => pos k (List.mem_cons_of_mem _ hk)
    simp only [aaH,aaSum,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at r ⊢
    exact ⟨add_le_add p.1 r.1,add_le_add p.2 r.2⟩

theorem aaWindow {u v : List ℕ} (pu : ∀ d ∈ u, 0 < d) (pv : ∀ d ∈ v, 0 < d)
    (test : ∀ i : ℕ, 56 ≤ i → i < 200 → aaSum v (i+1) < 136 * aaSum u (i-1))
    (x : ℝ) (lo : Real.log 128 ≤ x) (hi : x ≤ 200 * aaStep) :
    0 < aaDiff u v x := by
  have anchor : Real.log 128 = 56 * aaStep := by
    rw [show (128:ℝ) = 2^7 by norm_num,Real.log_pow]
    unfold aaStep
    push_cast; ring
  rw [anchor] at lo
  obtain ⟨i,si,ti,l,h⟩ : ∃ i : ℕ, 56 ≤ i ∧ i < 200 ∧
      i * aaStep ≤ x ∧ x ≤ (i+1:ℝ)*aaStep := by
    rcases hi.eq_or_lt with eq|lt
    · exact ⟨199,by decide,by decide,by rw [eq]; push_cast; linarith [aaStepPos],
        by rw [eq]; norm_num⟩
    have a := (le_div_iff₀ aaStepPos).mpr lo
    have b := (div_lt_iff₀ aaStepPos).mpr lt
    refine ⟨⌊x/aaStep⌋₊,Nat.le_floor (by norm_num; exact a),?_,?_,?_⟩
    · exact (Nat.floor_lt (by linarith : 0 ≤ x/aaStep)).mpr (by norm_num; exact b)
    · exact (le_div_iff₀ aaStepPos).mp (Nat.floor_le (by linarith))
    · exact ((div_lt_iff₀ aaStepPos).mp (Nat.lt_floor_add_one _)).le
  have p := (aaBand u pu l h).1
  have q := (aaBand v pv l h).2
  have grid : (aaSum v (i+1):ℝ) < 136 * (aaSum u (i-1):ℝ) := by
    exact_mod_cast test i si ti
  have bound := mul_lt_mul_of_pos_right grid (pow_pos aaStepPos 2)
  rw [mul_assoc] at bound
  exact sub_pos.mpr (q.trans_lt (bound.trans_le (mul_le_mul_of_nonneg_left p (by norm_num))))

#print axioms aaBand
#print axioms aaWindow
end Pairing.Work.Growth
