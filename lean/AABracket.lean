import AABracketTest

noncomputable section
namespace Pairing.Work.Growth
open Board
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
attribute [local irreducible] nScore

private theorem abInt (k d : ℕ) (ok : aaVerify18 (zK k) d = true) :
    (d:ℝ) < 1000*nScore k 18 ∧ 1000*nScore k 18 < (d:ℝ)+1 :=
  aaVerified18 (zK k) k ((Study03.B:ℝ)^k) (pow_pos (by norm_num [Study03.B]) _)
    (zKBound k) d ok

theorem aaThousandths18 :
    (1404 < 1000*nScore 3 18 ∧ 1000*nScore 3 18 < 1405) ∧
    (616 < 1000*nScore 4 18 ∧ 1000*nScore 4 18 < 617) := by
  have a := abInt 3 1404 (by decide +kernel)
  have b := abInt 4 616 (by decide +kernel)
  have h (f : ℝ → ℝ)
      (u : (↑(1404:ℕ):ℝ) < 1000*f (↑(3:ℕ)) ∧ 1000*f (↑(3:ℕ)) < (↑(1404:ℕ):ℝ)+1)
      (v : (↑(616:ℕ):ℝ) < 1000*f (↑(4:ℕ)) ∧ 1000*f (↑(4:ℕ)) < (↑(616:ℕ):ℝ)+1) :
      (1404 < 1000*f 3 ∧ 1000*f 3 < 1405) ∧ (616 < 1000*f 4 ∧ 1000*f 4 < 617) := by
    push_cast at u v
    exact ⟨⟨u.1,by linarith⟩,⟨v.1,by linarith⟩⟩
  exact h (fun x => nScore x 18) a b

theorem aaTenths18 :
    (14 < 10*nScore 3 18 ∧ 10*nScore 3 18 < 15) ∧
    (6 < 10*nScore 4 18 ∧ 10*nScore 4 18 < 7) := by
  have h (x y : ℝ) (a : (1404 < 1000*x ∧ 1000*x < 1405) ∧
      (616 < 1000*y ∧ 1000*y < 617)) :
      (14 < 10*x ∧ 10*x < 15) ∧ (6 < 10*y ∧ 10*y < 7) := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  exact h _ _ aaThousandths18

theorem aaLocal18 {x y : ℝ} (hx : 0 < x)
    (up : 1 < nScore x 18) (dn : nScore y 18 < 1) (hy : 0 < y) :
    ∃! v : ℝ, v ∈ Set.Ioo x y ∧ nScore v 18 = 1 := by
  obtain ⟨v,_,eq,left,right,unique⟩ := aaEighteen
  have lo : x < v := by
    rcases lt_trichotomy x v with h|h|h
    · exact h
    · exact False.elim (up.ne' ((unique x hx).mpr h))
    · exact False.elim ((right x h).not_ge up.le)
  have hi : v < y := by
    rcases lt_trichotomy y v with h|h|h
    · exact False.elim (dn.not_ge (left y hy h).le)
    · exact False.elim (dn.ne ((unique y hy).mpr h))
    · exact h
  exact ⟨v,⟨⟨lo,hi⟩,eq⟩,fun z hz => (unique z (hx.trans hz.1.1)).mp hz.2⟩

theorem aaBracket : ∃! v : ℝ, v ∈ Set.Ioo (3:ℝ) 4 ∧ nScore v 18 = 1 := by
  have h (x y : ℝ) (a : (14 < 10*x ∧ 10*x < 15) ∧ (6 < 10*y ∧ 10*y < 7)) :
      1 < x ∧ y < 1 := by constructor <;> linarith
  have e := h _ _ aaTenths18
  exact aaLocal18 (by norm_num : (0:ℝ)<3) e.1 e.2 (by norm_num)

#print axioms aaThousandths18
#print axioms aaTenths18
#print axioms aaBracket
end Pairing.Work.Growth
