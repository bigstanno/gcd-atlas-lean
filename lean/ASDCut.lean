import ASDCert
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2200000
variable {p q d : ℕ} {a : ℝ}

/-- The polynomial margin is positive throughout 0 ≤ x ≤ 1/4.
Bound each negative monomial by the preceding power divided by 4. -/
private theorem asdMargin {x : ℝ} (xp : 0 ≤ x) (xu : x ≤ 1/4) (xa : x = 3/4-2*a) :
    (1+3*asdWeight a)*(1+405397/1000000)+(1-2*a) <
      (1-asdWeight a)*((1+1681792/1000000*(1-(7/10)*x))/2)*(9030020/1000000*(1+2*x)^4) := by
  have h : a = (3/4-x)/2 := by linarith only [xa]
  rw [h,asdWeight]
  have sp : 0 < 2*4-(3-4*x) := by linarith only [xp]
  field_simp
  linarith only [xp, pow_nonneg xp 2, pow_nonneg xp 3, pow_nonneg xp 4,
    pow_nonneg xp 5, pow_nonneg xp 6, pow_nonneg xp 7,
    mul_le_mul_of_nonneg_left xu xp, mul_le_mul_of_nonneg_left xu (pow_nonneg xp 2),
    mul_le_mul_of_nonneg_left xu (pow_nonneg xp 3),
    mul_le_mul_of_nonneg_left xu (pow_nonneg xp 4),
    mul_le_mul_of_nonneg_left xu (pow_nonneg xp 5),
    mul_le_mul_of_nonneg_left xu (pow_nonneg xp 6)]

theorem asdCut (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (hd : 1 ≤ d)
    (large : 6649*d ≤ 2*(p*q)) (lo : 1/4 ≤ a) (hi : a ≤ 3/8) :
    0 < anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a := by
  have xp : 0 ≤ 3/4-2*a := by linarith
  have xu : 3/4-2*a ≤ 1/4 := by linarith
  refine asdCert (r:=4) (u:=3) hp hq pg le hd (by decide : 6561 ≤ 6649) large
    (by linarith) (by linarith) xp (by linarith) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (asdMargin xp xu rfl)
  all_goals norm_num

theorem asdZone (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (lo : 1/4 ≤ a) (hi : a ≤ 3/8) :
    ∀ d, 1 ≤ d → 6649*d ≤ 2*(p*q) → 0 < anGain (2*(p*q)) ((2*(p*q)-1)/d) 1 d a :=
  fun _ hd large => asdCut hp hq pg le hd large lo hi

theorem asdShort (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (hd : 1 ≤ d)
    (lo : 1/4 ≤ a) (hi : a ≤ 3/8) (bad : afPart (2*(p*q)-1) a d ≤ 0) :
    (2*(p*q)-1)/d < 6649 := by
  rw [Nat.div_lt_iff_lt_mul hd]
  apply lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_not_ge ?_)
  intro h
  exact (apShortOfGain (by omega) hd (by linarith) bad).not_gt (asdCut hp hq pg le hd h lo hi)

#print axioms asdCut
#print axioms asdZone
#print axioms asdShort
end Pairing.Work.Growth
