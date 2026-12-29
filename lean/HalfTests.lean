import Check03
open Study03
namespace Halves
def rev (n : ℕ) := 10 ≤ n ∧ 2 ∣ n ∧ Nat.Prime (n/2)
instance (n : ℕ) : Decidable (rev n) := by unfold rev; infer_instance
def B : ℕ := 1000000000000
def K (u : Bool) (i j : ℕ) :=
  Nat.sqrt (B^2 * Nat.gcd (i+1) (j+1)^6 / ((i+1)*(j+1))^3) + u.toNat
def testQ (u : Bool) (m : ℕ) :=
  count m fun i j => K u i j * K u i m * K u j m
def testE (u : Bool) (m : ℕ) :=
  count m (K u) * count m (fun i j => K u i m * K u j m)

def direct (n : ℕ) : Bool :=
  let m := n-1
  if rev n then decide (m*(m-1)*testQ true m < testE false m)
  else decide (testE true m < m*(m-1)*testQ false m)

def passes (n a b : ℕ) : Bool :=
  let t := Nat.sqrt (ell n ^3)+1
  decide (8*(a^2 + (if special n then t*a*b else 0)) < mult n*(n-2)*b^2)
def cheapTest (n : ℕ) :=
  let a := topProd (part n)
  let b := botProd (part n)
  if special n then passes n (9*ell n*(a-b)) (2*b) else passes n (3*ell n*(a-b)) b
def upper (n : ℕ) := acc (n-1) fun i => K true i (n-1)
def fallback (n : ℕ) :=
  decide (64 * ell n ^ 3 * upper n ^ 2 <
    (8*mult n*(n-2) + (if special n then 8*ell n^3 else 0))*B^2)
def small (n : ℕ) := n≤144 ∨ n=154 ∨ n=286 ∨ n=646
instance (n : ℕ) : Decidable (small n) := by unfold small;infer_instance
def initial (n : ℕ) := if 4≤n ∧ (small n ∨ rev n) then direct n else true
def middle (n : ℕ) := if small n ∨ rev n then true else cheapTest n || fallback n
end Halves
