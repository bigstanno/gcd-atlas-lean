import Check03
namespace Study03
set_option maxRecDepth 10000 in
theorem midCert : run 0 1000000 = true := by native_decide
theorem mid_ok {n : ℕ} (h : n < 1000000) : ok n = true := by
  simpa using List.all_eq_true.mp midCert n (List.mem_range.mpr h)
#print axioms mid_ok
end Study03
