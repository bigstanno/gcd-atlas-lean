import ZConvex

noncomputable section
namespace Pairing.Work.Growth
open Study03
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

/-- Integral check using the upper end of Study 03's certified enclosure. -/
def zTinyCheck (p n : ℕ) : Prop :=
  (2*p)^2 * Study03.testE true (n-1) < 8 * (Study03.B^3 * ((n-1)*(n-1-1)))

instance (p n : ℕ) : Decidable (zTinyCheck p n) := by unfold zTinyCheck; infer_instance

theorem zTiny18 : zTinyCheck 3 18 := by decide +kernel
theorem zTiny30 : zTinyCheck 3 30 := by decide +kernel
theorem zTiny42 : zTinyCheck 3 42 := by decide +kernel
theorem zTiny66 : zTinyCheck 3 66 := by decide +kernel
theorem zTiny78 : zTinyCheck 3 78 := by decide +kernel
theorem zTiny102 : zTinyCheck 3 102 := by decide +kernel
theorem zTiny114 : zTinyCheck 3 114 := by decide +kernel
theorem zTiny138 : zTinyCheck 3 138 := by decide +kernel
theorem zTiny50 : zTinyCheck 5 50 := by decide +kernel
theorem zTiny70 : zTinyCheck 5 70 := by decide +kernel
theorem zTiny110 : zTinyCheck 5 110 := by decide +kernel
theorem zTiny130 : zTinyCheck 5 130 := by decide +kernel
theorem zTiny98 : zTinyCheck 7 98 := by decide +kernel

#print axioms zTiny18
#print axioms zTiny30
#print axioms zTiny42
#print axioms zTiny66
#print axioms zTiny78
#print axioms zTiny102
#print axioms zTiny114
#print axioms zTiny138
#print axioms zTiny50
#print axioms zTiny70
#print axioms zTiny110
#print axioms zTiny130
#print axioms zTiny98
end Pairing.Work.Growth
