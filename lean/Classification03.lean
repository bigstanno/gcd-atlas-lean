import Tail03
import Finite03
import Early03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

theorem classification {n : ℕ} (hn : 4 ≤ n) : verdict n := by
  by_cases h : n≤144
  · exact early_ok hn (by omega) (.inl h)
  unfold verdict
  split
  · exact all_twice (by assumption)
  · rename_i nr
    apply goodSign (by omega)
    rcases lt_or_ge n 1000000 with a|a
    · exact midGood (by omega) a nr
    · exact tailGood a nr

lemma expected_pos {m : ℕ} (hm : 2 ≤ m) : 0 < expected m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have a : 0 < (m:ℝ)-1 := by linarith
  rw [expected,edges_eq]
  exact mul_pos (div_pos (pairPos hm kn) (by positivity)) (div_pos (crossP hm) a)

def ratio (n : ℕ) := observed (n-1) / expected (n-1)

theorem study03 {n : ℕ} (hn : 4 ≤ n) :
    (ratio n < 1 ↔ ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ n = 2*p) ∧
    (1 < ratio n ↔ ¬rev n) := by
  have e : rev n ↔ ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ n = 2*p := by
    constructor
    · rintro ⟨b,d,p⟩
      exact ⟨n/2,p,by omega,by omega⟩
    · rintro ⟨p,h,b,rfl⟩
      exact ⟨by omega,by omega,by simpa using h⟩
  have p := expected_pos (show 2≤n-1 by omega)
  rw [← e,ratio,div_lt_one p,one_lt_div p]
  have r := classification hn
  by_cases s : rev n
  · simp [verdict,s] at r
    simp [s,r,not_lt.mpr r.le]
  · simp [verdict,s] at r
    simp [s,r,not_lt.mpr r.le]
#print axioms study03
end Study03
