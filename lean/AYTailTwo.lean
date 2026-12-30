import Spec

/- Integer test and scalar implications for the uniform tail draft.
   No assertion of a full graph proof in this module. -/
namespace Pairing.Work.Growth.Dichotomy.Two
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def eligible (n : ℕ) : Bool :=
  if 2 ∣ n then decide (4 ∣ n ∧ ¬ 3 ∣ n)
  else (List.range n).all fun r =>
    decide (r.Prime → r ∣ n → ¬ (n.minFac < r ∧ r < 2*n.minFac))

theorem includeAll {n : ℕ} (h : IsPersistent n) : eligible n = true := by
  unfold eligible
  rcases h with ⟨he,h4,h3⟩ | ⟨ho,hp⟩
  · rw [ite_eq_left he]; exact decide_eq_true ⟨h4,h3⟩
  · rw [ite_eq_right ho]
    exact List.all_eq_true.mpr (fun r _ => decide_eq_true (hp r))

def units (n : ℕ) : ℕ :=
  let p := n.minFac
  ((List.range (n-1)).map fun j =>
    let i := j+1
    let b := (cost n i)^2
    if i = n/p then 0 else (4096*p^2+b-1)/b).sum

def valid (n : ℕ) : Bool :=
  decide (8*1024*units n + (units n)^2 < 2*(n-2)*1024^2)

private theorem checked :
    (List.range 128).all (fun n => !(decide (14 ≤ n) && eligible n) || valid n) = true := by
  decide +kernel

theorem finite {n : ℕ} (l : 14 ≤ n) (u : n < 128) (h : IsPersistent n) :
    8*1024*units n + (units n)^2 < 2*(n-2)*1024^2 := by
  have e := List.all_eq_true.mp checked n (List.mem_range.mpr u)
  simpa [l, includeAll h, valid] using e

theorem ceilUnit (p b : ℕ) (h : 0 < b) :
    4096*p^2 ≤ ((4096*p^2+b-1)/b)*b := by
  rw [Nat.mul_comm _ b]
  have eq := Nat.div_add_mod (4096*p^2+b-1) b
  have lt := Nat.mod_lt (4096*p^2+b-1) h
  omega

theorem block {p q : ℝ} (hp : 2 ≤ p) (hq : 2*p+1 ≤ q) :
    (2*p)^2 ≤ q*(q-1) := by
  nlinarith [mul_le_mul (show 2*p ≤ q by linarith)
    (show 2*p ≤ q-1 by linarith) (by linarith) (by linarith)]

theorem scalar (k : ℕ) :
    (109+15*k)^2+72*(109+15*k)+324 < 162*128*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 2 k]
    nlinarith

theorem control {m A W V S : ℝ} (hm : 3 ≤ m) (ha : 2 ≤ A) (hw : W ≤ 4*m)
    (hv : V ≤ 2*S+S^2/4) (wp : 0 < W) (vp : 0 < V)
    (ok : 8*S + S^2 < 2*(m-1)) : 1 < (A/V)/(W/(m*(m-1))) := by
  have mp : 0 < m*(m-1) := by nlinarith
  have v : V < (m-1)/2 := by linarith
  rw [lt_div_iff₀ (div_pos wp mp),one_mul,div_lt_div_iff₀ mp vp]
  calc
    W*V ≤ 4*m*V := mul_le_mul_of_nonneg_right hw vp.le
    _ < 4*m*((m-1)/2) := mul_lt_mul_of_pos_left v (by linarith)
    _ = 2*(m*(m-1)) := by ring
    _ ≤ A*(m*(m-1)) := mul_le_mul_of_nonneg_right ha mp.le

/-- The six unordered (old cost, rescaled incident-product cost) pairs at 5. -/
def pairs5 : List (ℕ × ℕ) := [(2,2),(3,3),(6,6),(4,4),(2,8),(12,12)]

def floor5 : ℕ → ℕ
  | 2 => 1098767618496
  | 3 => 1098332634375
  | 4 => 1098024112668
  | 6 => 1097589422889
  | 8 => 1097281109950
  | 9 => 1097154905196
  | 12 => 1096846714313
  | 16 => 1096538610001
  | 36 => 1095670578468
  | 144 => 1094188259867
  | _ => 0

def q5 : ℕ := 2^40

theorem floors5 : ∀ z ∈ pairs5, ∀ d ∈ [z.1,z.2,z.1*z.2],
    (floor5 d)^1024 * d ≤ q5^1024 ∧ q5^1024 < (floor5 d + 1)^1024 * d := by
  decide +kernel

theorem endpoint5 :
    let x := (pairs5.map fun z => floor5 z.1).sum
    let y := (pairs5.map fun z => floor5 z.2).sum
    let xy := (pairs5.map fun z => floor5 (z.1*z.2)).sum
    (10^9+236)*(x+6)*(y+6) < 6*q5*xy*10^9 ∧
    6*q5*(xy+6)*10^9 < (10^9+237)*x*y := by
  decide +kernel

/-- A scalar cutoff for the separate prime argument at a = 7/8.
    The first inequality bounds 2^(3/4), the second sets m >= 1526. -/
theorem rightConstants : (8 : ℝ) < (27/16 : ℝ)^4 ∧ (5/2 : ℝ)^8 < 1526 := by
  norm_num

theorem rightMargin {u : ℝ} (h : 5/2 ≤ u) : 9*(8*u-7)^2 < u^8-1 := by
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le h
  rw [← sub_pos]
  ring_nf
  positivity

#print axioms rightConstants
#print axioms rightMargin
#print axioms floors5
#print axioms endpoint5
#print axioms finite
#print axioms ceilUnit
#print axioms block
#print axioms scalar
#print axioms control
end Pairing.Work.Growth.Dichotomy.Two
