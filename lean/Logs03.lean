import Div03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma logThree : 1 ≤ Real.log 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/10)
  rw [show (9:ℝ)/10=(10/9:ℝ)⁻¹ by norm_num,Real.log_inv] at h
  have g := Real.log_le_log (by norm_num : (0:ℝ)<(10/9:ℝ)^10) (by norm_num : (10/9:ℝ)^10 ≤ 3)
  rw [Real.log_pow] at g
  norm_num at g
  linarith

lemma logM : Real.log 1000000 ≤ 14 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<71/70)
  have t := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ (71/70:ℝ)^49)
  have g := Real.log_le_log (by norm_num : (0:ℝ)<1000000) (by norm_num : (1000000:ℝ) ≤ (2:ℝ)^20)
  rw [Real.log_pow] at t g
  norm_num at t g
  linarith

lemma logSmall {n : ℕ} (hn : 0 < n) (h : n < 1000000) : logB n ≤ 15 := by
  unfold logB
  have b : (n:ℝ) ≤ 1000000 := by exact_mod_cast h.le
  linarith [Real.log_le_log (by positivity) b,logM]

lemma scaleExists {n : ℕ} (hn : 1000000 ≤ n) :
    ∃ r : ℝ, 1 ≤ r ∧ (n:ℝ) = 1000000*r^4 ∧ logB n ≤ 15*r ∧ Real.log n ≤ 14*r := by
  let r := Real.sqrt (Real.sqrt ((n:ℝ)/1000000))
  have h : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have p : 1 ≤ r := by
    unfold r
    apply Real.one_le_sqrt.mpr
    apply Real.one_le_sqrt.mpr
    linarith
  have q : 0 < r := by linarith
  have e : (n:ℝ) = 1000000*r^4 := by
    rw [show (4:ℕ)=2*2 by rfl, pow_mul]
    unfold r
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have t : Real.log n ≤ 14*r := by
    rw [e,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [logM,Real.log_le_sub_one_of_pos q]
  exact ⟨r,p,e,by unfold logB;linarith,t⟩

#print axioms scaleExists
end Study03
