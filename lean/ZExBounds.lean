import PIdentity
import Signs03
import NFixed

noncomputable section
namespace Pairing.Work.Growth
open Board Study03
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

def zK (k : ℕ) (u : Bool) (i j : ℕ) := (Study03.K u i j)^k
def zNum (k : ℕ) (u : Bool) :=
  Study03.count 29 fun i j => zK k u i j * (zK k u i 29 * zK k u j 29)
def zDen (k : ℕ) (u : Bool) :=
  Study03.count 29 (zK k u) *
    Study03.count 29 (fun i j => zK k u i 29 * zK k u j 29)

theorem zKBound (k i j : ℕ) :
    between (zK k false i j) (zK k true i j)
      ((Study03.B:ℝ)^k * Arrival.kernel k i j) := by
  rw [Halves.power (k:ℝ),Real.rpow_natCast,← mul_pow]
  unfold between zK
  push_cast
  have h := kernelB i j
  exact ⟨pow_le_pow_left₀ (by positivity) h.1 _,
    pow_le_pow_left₀ ((Nat.cast_nonneg _).trans h.1) h.2 _⟩

/-- A finite integer test for a tenth-wide enclosure at a natural exponent.
All interval operations use outward rounding on positive quantities. -/
theorem zChecked (k d : ℕ)
    (ok : 0 < zDen k false ∧ d*zDen k true < 8120*zNum k false ∧
      8120*zNum k true < (d+1)*zDen k false) :
    (d:ℝ) < 10*nScore k 30 ∧ 10*nScore k 30 < (d:ℝ)+1 := by
  let w := Arrival.kernel (k:ℝ)
  let c := (Study03.B:ℝ)^k
  let f := fun i j => w i 29 * w j 29
  let Q := pairs 29 (fun i j => w i j * f i j)
  let E := pairs 29 w * pairs 29 f
  have id : nScore k 30 = 812*Q/E := by
    rw [pIdentity (k:ℝ) (by decide : 4 ≤ 30)]
    change (Study03.total (m:=29) (fun i j => w i j * f i j) /
      Study03.total (m:=29) (fun i j => f i j)) /
      (Study03.total (m:=29) (fun i j => w i j) / ((↑(29:ℕ):ℝ)*(↑(29:ℕ)-1))) = _
    rw [Study03.bridge (fun i j => w i j * f i j),Study03.bridge f,Study03.bridge w]
    unfold E Q
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have leg (i j : ℕ) :
      between (zK k false i 29 * zK k false j 29) (zK k true i 29 * zK k true j 29)
        (c^2*f i j) := by
    convert times (zKBound k i 29) (zKBound k j 29) using 1
    unfold c f w
    ring
  have q : between (zNum k false) (zNum k true) (c^3*Q) := by
    unfold zNum Q
    apply pairB
    intro i j
    convert times (zKBound k i j) (leg i j) using 1
    unfold c w
    ring
  have e : between (zDen k false) (zDen k true) (c^3*E) := by
    have lo := pairB 29 (v:=w) c (zKBound k)
    have hi := pairB 29 (v:=f)
      (f:=fun i j => zK k false i 29 * zK k false j 29)
      (g:=fun i j => zK k true i 29 * zK k true j 29) (c^2) leg
    unfold zDen E
    convert times lo hi using 1
    ring
  have ep : 0 < c^3*E := lt_of_lt_of_le (by exact_mod_cast ok.1) e.1
  have cp : 0 < c := by unfold c; exact pow_pos (by norm_num [Study03.B]) _
  have eq : 10*nScore k 30 = (8120*(c^3*Q))/(c^3*E) := by
    rw [id,← mul_div_assoc,← mul_div_mul_left _ _ (pow_ne_zero 3 cp.ne')]
    ring
  rw [eq,lt_div_iff₀ ep,div_lt_iff₀ ep]
  constructor
  · have a : (d:ℝ)*zDen k true < 8120*(zNum k false:ℝ) := by exact_mod_cast ok.2.1
    exact (mul_le_mul_of_nonneg_left e.2 (by positivity)).trans_lt
      (a.trans_le (mul_le_mul_of_nonneg_left q.1 (by norm_num)))
  · have b : 8120*(zNum k true:ℝ) < ((d:ℝ)+1)*zDen k false := by exact_mod_cast ok.2.2
    exact (mul_le_mul_of_nonneg_left q.2 (by norm_num)).trans_lt
      (b.trans_le (mul_le_mul_of_nonneg_left e.1 (by positivity)))

#print axioms zChecked
end Pairing.Work.Growth
