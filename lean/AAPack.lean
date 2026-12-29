import AASum

namespace Pairing.Work.Growth
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

/-- Store a histogram in base 65536. Each term contributes one unit in
its logarithm bin. Short lists cannot generate a carry between bins. -/
def aaPackTerm (d : ℕ) : ℕ := Nat.pow 65536 (Nat.log2 (Nat.pow d 8))

private def aaCarry (l : List ℕ) (t : ℕ) : ℕ :=
  (l.map fun d => if t ≤ Nat.log2 (d^8) then 65536^(Nat.log2 (d^8)-t) else 0).sum

private def aaBin (l : List ℕ) (t : ℕ) : ℕ :=
  (l.map fun d => if t = Nat.log2 (d^8) then 1 else 0).sum

private def aaPending (l : List ℕ) (i t : ℕ) : ℕ :=
  (l.map fun d => if t ≤ Nat.log2 (d^8) then (i+t-Nat.log2 (d^8))^2 else 0).sum

private theorem aaBinLe (l : List ℕ) (t : ℕ) : aaBin l t ≤ l.length := by
  induction l with
  | nil => simp [aaBin]
  | cons d l ih =>
    unfold aaBin at *
    rw [List.map_cons,List.sum_cons,List.length_cons]
    split <;> omega

private theorem aaCarryStep (l : List ℕ) (t : ℕ) :
    aaCarry l t = aaBin l t + 65536 * aaCarry l (t+1) := by
  have eq (k : ℕ) : (if t ≤ k then 65536^(k-t) else 0) =
      (if t = k then 1 else 0) + 65536 * (if t+1 ≤ k then 65536^(k-(t+1)) else 0) := by
    rcases lt_trichotomy t k with lt|e|gt
    · rw [ite_eq_left lt.le,ite_eq_right lt.ne,ite_eq_left (show t+1 ≤ k from lt),zero_add,
        show k-t = k-(t+1)+1 by omega,pow_succ']
    · subst k
      simp
    · simp [not_le.mpr gt,gt.ne',show ¬ t+1 ≤ k by omega]
  induction l with
  | nil => simp [aaCarry,aaBin]
  | cons d l ih =>
    unfold aaCarry aaBin at *
    simp only [List.map_cons,List.sum_cons]
    rw [eq,ih]
    ring

private theorem aaPendingStep (l : List ℕ) (i t : ℕ) :
    aaPending l (i+1) t = aaBin l t * (i+1)^2 + aaPending l i (t+1) := by
  have eq (k : ℕ) : (if t ≤ k then (i+1+t-k)^2 else 0) =
      (if t = k then 1 else 0) * (i+1)^2 +
      (if t+1 ≤ k then (i+(t+1)-k)^2 else 0) := by
    rcases lt_trichotomy t k with lt|e|gt
    · rw [ite_eq_left lt.le,ite_eq_right lt.ne,ite_eq_left (show t+1 ≤ k from lt),zero_mul,zero_add,
        show i+1+t = i+(t+1) by omega]
    · subst k
      simp
    · simp [not_le.mpr gt,gt.ne',show ¬ t+1 ≤ k by omega]
  induction l with
  | nil => simp [aaPending,aaBin]
  | cons d l ih =>
    unfold aaPending aaBin at *
    simp only [List.map_cons,List.sum_cons]
    rw [eq,ih]
    ring

/-- Evaluate an integer hinge square by consuming one histogram digit
at each step, stopping once the remaining bins have zero weight. -/
def aaEval : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, x => Nat.add (Nat.mul (Nat.mod x 65536) (Nat.mul (i+1) (i+1)))
      (aaEval i (Nat.div x 65536))

private theorem aaPendingEq (l : List ℕ) (short : l.length < 65536) (i t : ℕ) :
    aaPending l i t = aaEval i (aaCarry l t) := by
  induction i generalizing t with
  | zero =>
    have vanish (k : ℕ) : (if t ≤ k then (0+t-k)^2 else 0) = 0 := by
      split
      · rename_i h
        rw [zero_add,Nat.sub_eq_zero_of_le h]
        decide
      · rfl
    simp only [aaPending,aaEval,vanish]
    simp
  | succ i ih =>
    have lt := (aaBinLe l t).trans_lt short
    have md : aaCarry l t % 65536 = aaBin l t := by
      rw [aaCarryStep,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    have dv : aaCarry l t / 65536 = aaCarry l (t+1) := by
      rw [aaCarryStep,Nat.add_mul_div_left _ _ (by decide : 0 < 65536),
        Nat.div_eq_of_lt lt,zero_add]
    rw [aaPendingStep,aaEval]
    change _ = aaCarry l t % 65536 * ((i+1)*(i+1)) + aaEval i (aaCarry l t / 65536)
    rw [md,dv,ih,sq]

theorem aaPacked (l : List ℕ) (short : l.length < 65536) (i : ℕ) :
    aaSum l i = aaEval i (l.map aaPackTerm).sum := by
  have eq := aaPendingEq l short i 0
  simp only [aaPending,aaCarry,Nat.zero_le,ite_true,add_zero,Nat.sub_zero] at eq
  exact eq

#print axioms aaPacked
end Pairing.Work.Growth
