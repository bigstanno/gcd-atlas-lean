import ZEdgeBound

noncomputable section
namespace Pairing.Work.Growth

/-- Uniform early-edge mass bound at exponent one-half.
    Study03.total counts both orders and omits the diagonal. -/
theorem zEdgeHalf {m : ℕ} (hm : 2 ≤ m) :
    Study03.total (m:=m) (fun i j => Arrival.kernel (1/2) i j) ≤
      4 * (m:ℝ) * (1+Real.log m) :=
  zEdgeHalfBound hm

#print axioms zEdgeHalf
end Pairing.Work.Growth
