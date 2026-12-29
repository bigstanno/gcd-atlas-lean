import ANExtend
noncomputable section
namespace Pairing.Work.Growth
open Board

variable {n q i j k : ℕ} {l r : alTab} {R : ℕ → ℕ}
attribute [local irreducible] ahDom anCost alHN alLP

/-- One independently reusable enclosure of all powers at tick i/2048. -/
def aucPoint (n i : ℕ) (t : alTab) : Bool :=
  alValid n t && decide (t.k*2048 = i*t.b)

theorem aucTime (h : aucPoint n i l = true) :
    alValid n l = true ∧ alTime l = (i:ℝ)/2048 := by
  simp only [aucPoint,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ok,tick⟩ := h
  refine ⟨ok,?_⟩
  simp only [alValid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have bp := ok.2.1
  rw [alTime,div_eq_div_iff (by positivity) (by norm_num)]
  exact_mod_cast tick

/-- A closed real interval. Adjacent certificates must share their exact tick. -/
def aucSpan (n q i j : ℕ) : Prop :=
  ∀ a : ℝ, (i:ℝ)/2048 ≤ a → a ≤ (j:ℝ)/2048 → ahDom n a {1,q}

theorem aucSegment (hn : 4 ≤ n) (prime : q.Prime) (uq : q ≤ n-1)
    (good : anCheck n R) (left : aucPoint n i l = true) (right : aucPoint n j r = true)
    (test : alHN n 1 l r + alHN n q l r + anCost n R l r < alLP n 1 l r + alLP n q l r) :
    aucSpan n q i j := by
  intro a lo up
  obtain ⟨lv,h⟩ := aucTime left
  obtain ⟨rv,g⟩ := aucTime right
  exact anDominates hn prime uq lv rv (h.le.trans lo) (up.trans g.ge) good test

theorem aucJoin (left : aucSpan n q i j) (right : aucSpan n q j k) :
    aucSpan n q i k := by
  intro a lo up
  rcases le_total a ((j:ℝ)/2048) with h|h
  · exact left a lo h
  · exact right a h up

theorem aucFull (h : aucSpan n q 1 2048) {a : ℝ} (lo : 1/2048 ≤ a) (up : a ≤ 1) :
    ahDom n a {1,q} :=
  h a (by norm_num; exact lo) (by norm_num; exact up)

#print axioms aucTime
#print axioms aucSegment
#print axioms aucJoin
#print axioms aucFull

end Pairing.Work.Growth
