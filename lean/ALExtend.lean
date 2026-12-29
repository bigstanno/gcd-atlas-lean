import ALDominates
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

def alAt (i : ℕ) := (alTick i:ℝ)/2048

theorem alSegment (hn : 4 ≤ n) (prime : q.Prime) (uq : q ≤ n-1) {i : ℕ}
    (row : alRow n q i) (lo : alAt i ≤ a) (up : a ≤ alAt (i+1)) :
    ahDom n a {1,q} := by
  obtain ⟨l,r,h⟩ := row
  simp only [alPass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨lv,rv,e,f,t⟩ := h
  have eq (x : alTab) (j : ℕ) (ok : alValid n x = true)
      (s : x.k*2048 = alTick j*x.b) : alTime x = alAt j := by
    simp only [alValid,Bool.and_eq_true,decide_eq_true_eq] at ok
    have bp := ok.2.1
    rw [alTime,alAt,div_eq_div_iff (by positivity) (by norm_num)]
    exact_mod_cast s
  exact alDominates hn prime uq lv rv ((eq l i lv e).le.trans lo)
    (up.trans (eq r (i+1) rv f).ge) t

theorem alAll (hn : 4 ≤ n) (prime : q.Prime) (uq : q ≤ n-1)
    (cert : ∀ i < 64, alRow n q i) (lo : 1/2048 ≤ a) (up : a ≤ 1) :
    ahDom n a {1,q} := by
  have z : alAt 0 ≤ a := by norm_num [alAt,alTick]; exact lo
  have cover (i : ℕ) (hi : i < 64) (t : a ≤ alAt (i+1)) : ahDom n a {1,q} := by
    induction i with
    | zero => exact alSegment hn prime uq (cert 0 hi) z t
    | succ i ih =>
      rcases le_total a (alAt (i+1)) with l|u
      · exact ih (by omega) l
      · exact alSegment hn prime uq (cert (i+1) hi) u t
  exact cover 63 (by decide) (by norm_num [alAt,alTick]; exact up)

theorem alFromDuo {p : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (small : q < 4096)
    (h : ∀ a : ℝ, 1/2048 ≤ a → a ≤ 1 → ahDom (2*(p*q)) a {1,q}) :
    ∃! a : ℝ, 0 < a ∧ nScore a (2*(p*q)) = 1 := by
  apply (aeGapIff hp hq pg le).mpr
  intro a lo hi
  rw [aeCut,ite_eq_right (not_le.mpr small)] at hi
  have ql := Nat.le_mul_of_pos_left q hp.pos
  apply ahToScore (by omega) (by linarith) _ (h a lo.le hi.le)
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  exact mem_Icc.mpr (by omega)

#print axioms alAll
#print axioms alFromDuo
end Pairing.Work.Growth
