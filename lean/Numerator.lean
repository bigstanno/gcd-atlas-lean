import Mix
open Set
noncomputable section
namespace Atlas
def origin : P := ⟨(0,0),by simp [prim]⟩
def freq (p : P) := (Real.log ((p.val.1:ℝ)+1)+Real.log ((p.val.2:ℝ)+1)-Real.log 2)*(-2)
def good (p : P) := p.val.1%2 = 0 ∧ p.val.2%2 = 0 ∧ p ≠ origin
open Classical in
lemma mixOdd : Mix true (fun s => (ratio s - 1)/u2 s) := by
  refine ⟨P,fun p => if good p then 1 else 0,fun p => if good p then freq p else 0,
    fun p => by dsimp; split <;> norm_num,?_,?_⟩
  · intro _ p
    dsimp
    split
    · next h =>
        have l : (2:ℝ) ≤ ((p.val.1:ℝ)+1)*(p.val.2+1) := by
          have q : p.val.1 ≠ 0 ∨ p.val.2 ≠ 0 := by
            by_contra! he
            exact h.2.2 (Subtype.ext (Prod.ext he.1 he.2))
          have t : 1 ≤ p.val.1 + p.val.2 := by omega
          have t' : (1:ℝ) ≤ (p.val.1:ℝ)+p.val.2 := by exact_mod_cast t
          nlinarith [show (0:ℝ) ≤ (p.val.1:ℝ)*p.val.2 by positivity]
        unfold freq
        apply mul_nonpos_of_nonneg_of_nonpos _ (by norm_num)
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact sub_nonneg.mpr (Real.log_le_log (by norm_num) l)
    · exact le_rfl
  intro s hs
  apply (((oddSeries hs).sub (hasSum_ite_eq origin 1)).div_const (u2 s)).congr_fun
  intro p
  by_cases h : p = origin
  · subst p
    simp [good,origin,oddPair,oddN,powN]
  simp only [good,h,ne_eq,not_false_eq_true,and_true,ite_false,sub_zero,oddPair,oddN]
  split_ifs <;> simp_all only [and_self,not_true_eq_false,and_false,false_and,
    zero_mul,mul_zero,zero_div,one_mul]
  (
    unfold freq powN u2
    rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<p.val.1+1),
        Real.rpow_def_of_pos (by positivity : (0:ℝ)<p.val.2+1),
        Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_add,← Real.exp_sub]
    congr 1; ring)

lemma mixZ : Mix true (fun s => zetaPos (2*s)) := by
  refine ⟨ℕ,fun _ => 1,fun i => Real.log ((i:ℝ)+1)*(-2),fun _ => zero_le_one,
    fun _ i => mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg (by simp)) (by norm_num),?_⟩
  intro s hs
  have a := hs.1
  apply (seriesSum (show 1<2*s by linarith)).hasSum.congr_fun
  intro i
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ) < i+1),one_mul,mul_assoc,neg_mul]

set_option maxHeartbeats 1500000 in
lemma mixC : Mix true numerator := by
  have tail := (((constant true 2 (by norm_num)).mul mixU).mul mixU).mul mixGeom
  have D := (constant true 8 (by norm_num)).add tail
  have K := (constant true 1 (by norm_num)).add
    (mixU.mul (((constant true 5 (by norm_num)).add mixU).add tail))
  apply (mixZ.mul (D.add (mixOdd.mul K))).congr
  intro s hs
  have a := hs.1
  have z4 := zero_lt_one.trans_le (zeta_bounds (show 1 < 4*s by linarith)).1
  have up : 0 < u2 s := by unfold u2; positivity
  have um := sub_pos.mpr (uLess hs)
  have us : (2:ℝ)^(-4*s) = u2 s ^ 2 := by
    unfold u2
    rw [sq,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1; ring
  unfold numerator ratio
  rw [us,show 1-u2 s^2=(1-u2 s)*(1+u2 s) by ring]
  rw [show (2:ℝ)^(-2*s)=u2 s by rfl]
  have plus : 0 < 1+u2 s := by positivity
  field_simp
  ring
#print axioms mixC
end Atlas
