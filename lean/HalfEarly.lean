import HalfTests
namespace Halves
set_option maxRecDepth 10000
theorem early_cert : (List.range 647).all (fun n => if n<256 ∨ small n then initial n else true) = true := by native_decide
#print axioms early_cert
end Halves
