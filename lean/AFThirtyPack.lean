import ADLater

namespace Pairing.Work.Growth
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

/-- Store a histogram in base 1048576. Each term contributes one unit in
its logarithm bin. Short lists cannot generate a carry between bins. -/
def afPackTerm (d : ℕ) : ℕ := Nat.pow 1048576 (d)

private def afCarry (l : List ℕ) (t : ℕ) : ℕ :=
  (l.map fun d => if t ≤ d then 1048576^(d-t) else 0).sum

private def afBin (l : List ℕ) (t : ℕ) : ℕ :=
  (l.map fun d => if t = d then 1 else 0).sum

private def afPending (l : List ℕ) (i t : ℕ) : ℕ :=
  (l.map fun d => if t ≤ d then (i+t-d) else 0).sum

private theorem afBinLe (l : List ℕ) (t : ℕ) : afBin l t ≤ l.length := by
  induction l with
  | nil => simp [afBin]
  | cons d l ih =>
    unfold afBin at *
    rw [List.map_cons,List.sum_cons,List.length_cons]
    split <;> omega

private theorem afCarryStep (l : List ℕ) (t : ℕ) :
    afCarry l t = afBin l t + 1048576 * afCarry l (t+1) := by
  have eq (k : ℕ) : (if t ≤ k then 1048576^(k-t) else 0) =
      (if t = k then 1 else 0) + 1048576 * (if t+1 ≤ k then 1048576^(k-(t+1)) else 0) := by
    rcases lt_trichotomy t k with lt|e|gt
    · rw [ite_eq_left lt.le,ite_eq_right lt.ne,ite_eq_left (show t+1 ≤ k from lt),zero_add,
        show k-t = k-(t+1)+1 by omega,pow_succ']
    · subst k
      simp
    · simp [not_le.mpr gt,gt.ne',show ¬ t+1 ≤ k by omega]
  induction l with
  | nil => simp [afCarry,afBin]
  | cons d l ih =>
    unfold afCarry afBin at *
    simp only [List.map_cons,List.sum_cons]
    rw [eq,ih]
    ring

private theorem afPendingStep (l : List ℕ) (i t : ℕ) :
    afPending l (i+1) t = afBin l t * (i+1) + afPending l i (t+1) := by
  have eq (k : ℕ) : (if t ≤ k then (i+1+t-k) else 0) =
      (if t = k then 1 else 0) * (i+1) +
      (if t+1 ≤ k then (i+(t+1)-k) else 0) := by
    rcases lt_trichotomy t k with lt|e|gt
    · rw [ite_eq_left lt.le,ite_eq_right lt.ne,ite_eq_left (show t+1 ≤ k from lt),zero_mul,zero_add,
        show i+1+t = i+(t+1) by omega]
    · subst k
      simp
    · simp [not_le.mpr gt,gt.ne',show ¬ t+1 ≤ k by omega]
  induction l with
  | nil => simp [afPending,afBin]
  | cons d l ih =>
    unfold afPending afBin at *
    simp only [List.map_cons,List.sum_cons]
    rw [eq,ih]
    ring

/-- Evaluate an integer hinge by consuming one histogram digit
at each step, stopping once the remaining bins have zero weight. -/
def afEval : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, x => Nat.add (Nat.mul (Nat.mod x 1048576) (i+1))
      (afEval i (Nat.div x 1048576))

private theorem afPendingEq (l : List ℕ) (short : l.length < 1048576) (i t : ℕ) :
    afPending l i t = afEval i (afCarry l t) := by
  induction i generalizing t with
  | zero =>
    have vanish (k : ℕ) : (if t ≤ k then (0+t-k) else 0) = 0 := by
      split
      · rename_i h
        rw [zero_add,Nat.sub_eq_zero_of_le h]

      · rfl
    simp only [afPending,afEval,vanish]
    simp
  | succ i ih =>
    have lt := (afBinLe l t).trans_lt short
    have md : afCarry l t % 1048576 = afBin l t := by
      rw [afCarryStep,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    have dv : afCarry l t / 1048576 = afCarry l (t+1) := by
      rw [afCarryStep,Nat.add_mul_div_left _ _ (by decide : 0 < 1048576),
        Nat.div_eq_of_lt lt,zero_add]
    rw [afPendingStep,afEval]
    change _ = afCarry l t % 1048576 * (i+1) + afEval i (afCarry l t / 1048576)
    rw [md,dv,ih]

theorem afPacked (l : List ℕ) (short : l.length < 1048576) (i : ℕ) :
    (l.map fun k => i-k).sum = afEval i (l.map afPackTerm).sum := by
  have eq := afPendingEq l short i 0
  simp only [afPending,afCarry,Nat.zero_le,ite_true,add_zero,Nat.sub_zero] at eq
  exact eq

#print axioms afPacked
end Pairing.Work.Growth

