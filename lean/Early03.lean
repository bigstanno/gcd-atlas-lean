import Signs03
namespace Study03
def early (n : ℕ) : Bool := if 4 ≤ n ∧ (n ≤ 144 ∨ rev n) then direct n else true
set_option maxRecDepth 6000 in
theorem early_cert : (List.range 1024).all early = true := by native_decide
theorem early_ok {n : ℕ} (hn : 4 ≤ n) (hm : n < 1024) (h : n ≤ 144 ∨ rev n) : verdict n := by
  have x := List.all_eq_true.mp early_cert n (List.mem_range.mpr hm)
  exact direct_ok n hn (by simpa [early,hn,h] using x)
theorem all_twice {n : ℕ} (hr : rev n) : observed (n-1) < expected (n-1) := by
  by_cases h : n < 1024
  · have x := early_ok (n:=n) (by have := hr.1;omega) h (Or.inr hr)
    simpa [verdict,hr] using x
  · have eq : 2*(n/2)=n := Nat.mul_div_cancel' hr.2.1
    exact eq ▸ (twice hr.2.2 (by omega))
#print axioms early_cert
#print axioms all_twice
end Study03
