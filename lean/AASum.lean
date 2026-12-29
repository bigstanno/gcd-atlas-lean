import ZPositive

namespace Pairing.Work.Growth

/-- Integer hinge-square sum on the eighth-bit logarithmic scale. -/
def aaSum (l : List ℕ) (i : ℕ) : ℕ :=
  (l.map fun d => (i - Nat.log2 (d^8))^2).sum

end Pairing.Work.Growth
