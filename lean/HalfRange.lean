import HalfTests
namespace Halves
set_option maxRecDepth 10000
theorem mid_cert : (List.range 1000000).all middle = true := by native_decide
#print axioms mid_cert
end Halves
