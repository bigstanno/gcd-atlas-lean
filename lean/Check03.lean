import Signs03
namespace Study03
def special (n : ℕ) := n%4=2
instance (n : ℕ) : Decidable (special n) := inferInstanceAs (Decidable (n%4=2))
def part (n : ℕ) := if special n then n/2 else n
def ell (n : ℕ) := (part n).minFac
def mult (n : ℕ) := if special n then 3 else 1
def primesOf (n : ℕ) := n.primeFactorsList.dedup
def topProd (n : ℕ) := (primesOf n).prod
def botProd (n : ℕ) := ((primesOf n).map (fun p => p-1)).prod
def fits (n a b : ℕ) := 4*(ell n*a)^2 < mult n*(n-2)*b^2
instance (n a b : ℕ) : Decidable (fits n a b) := by unfold fits; infer_instance
def cheap (n : ℕ) :=
  let a := topProd (part n)
  let b := botProd (part n)
  if special n then fits n (b+45*(a-b)) (2*b) else fits n (15*(a-b)) b
instance (n : ℕ) : Decidable (cheap n) := by unfold cheap;dsimp;split <;> infer_instance
def units (n : ℕ) := acc (n-1) fun i => K true i (n-1)
def ok (n : ℕ) : Bool :=
  if n ≤ 144 ∨ rev n then true else
  if cheap n then true else decide (fits n (units n) B)
def run (lo len : ℕ) := (List.range len).all fun i => ok (lo+i)
end Study03
