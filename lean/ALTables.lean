import ALLeg
import ALForms
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 2200000

/-- A rational exponent k/b and four packed tables at that exponent. -/
structure alTab where
  k : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  j : ℕ

def alTime (t : alTab) : ℝ := (t.k:ℝ) / t.b

def alValid (n : ℕ) (t : alTab) : Bool :=
  decide (0 < t.k) && (decide (0 < t.b) &&
  (alOK (n-1) t.k t.b t.x (fun _ => n) (fun i => i+1) &&
  (alOK (n-1) t.k t.b t.y (fun i => n * (Nat.gcd (i+1) n)^2) (fun i => i+1) &&
  (alOK (n-1) t.k t.b t.z (fun i => n^2 * (Nat.gcd (i+1) n)^2) (fun i => (i+1)^2) &&
   alOK (n-1) t.k t.b t.j (fun i => (i+1)^2) (fun _ => 1)))))

variable {n : ℕ} {t : alTab}

theorem alTimePos (h : alValid n t = true) : 0 < alTime t := by
  simp only [alValid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)

theorem alTabX (h : alValid n t = true) (d : ℕ) :
    (alLower (n-1) d t.x : ℝ) ≤ (alD:ℝ)^2 * alX n d (alTime t) ∧
    (alD:ℝ)^2 * alX n d (alTime t) ≤ (alUpper (n-1) d t.x : ℝ) := by
  simp only [alValid,Bool.and_eq_true,decide_eq_true_eq] at h
  have e : ahX n d (alTime t) =
      fun i => if d ∣ i+1 then ((n:ℝ)/(↑(i+1:ℕ):ℝ))^((t.k:ℝ)/t.b) else 0 := by
    funext i
    exact (alLines n d i (alTime t)).1
  rw [alX,e]
  exact alQuad (n:=n) h.2.1 h.2.2.1 d

theorem alTabY (h : alValid n t = true) :
    (alLower (n-1) 1 t.y : ℝ) ≤ (alD:ℝ)^2 * alY n (alTime t) ∧
    (alD:ℝ)^2 * alY n (alTime t) ≤ (alUpper (n-1) 1 t.y : ℝ) := by
  simp only [alValid,Bool.and_eq_true,decide_eq_true_eq] at h
  have e : ahL n 1 (alTime t) (alTime t) =
      fun i => if 1 ∣ i+1 then
        ((↑(n * (Nat.gcd (i+1) n)^2:ℕ):ℝ)/(↑(i+1:ℕ):ℝ))^((t.k:ℝ)/t.b) else 0 := by
    funext i
    rw [(alLines n 1 i (alTime t)).2.1,ite_eq_left (one_dvd _),alG,alF,Nat.cast_mul,Nat.cast_pow,
      div_mul_eq_mul_div,alTime]
  rw [alY,e]
  exact alQuad (n:=n) h.2.1 h.2.2.2.1 1

theorem alTabZ (h : alValid n t = true) (d : ℕ) :
    (alLower (n-1) d t.z : ℝ) ≤ (alD:ℝ)^2 * alZ n d (alTime t) ∧
    (alD:ℝ)^2 * alZ n d (alTime t) ≤ (alUpper (n-1) d t.z : ℝ) := by
  simp only [alValid,Bool.and_eq_true,decide_eq_true_eq] at h
  have e : ahL n d (alTime t) (2 * alTime t) =
      fun i => if d ∣ i+1 then
        ((↑(n^2 * (Nat.gcd (i+1) n)^2:ℕ):ℝ)/(↑((i+1)^2:ℕ):ℝ))^((t.k:ℝ)/t.b) else 0 := by
    funext i
    rw [(alLines n d i (alTime t)).2.2,alG,← mul_assoc,← sq,alF,div_pow,div_mul_eq_mul_div,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,alTime]
  rw [alZ,e]
  exact alQuad (n:=n) h.2.1 h.2.2.2.2.1 d

theorem alTabJ (h : alValid n t = true) {d : ℕ} (hd : 1 ≤ d) (hi : d ≤ n-1) :
    (alDigit t.j (d-1):ℝ) ≤ (alD:ℝ) * (d:ℝ)^(2*alTime t) ∧
    (alD:ℝ) * (d:ℝ)^(2*alTime t) ≤ (alDigit t.j (d-1):ℝ)+1 := by
  simp only [alValid,Bool.and_eq_true,decide_eq_true_eq] at h
  have z := alRoot h.2.1 h.2.2.2.2.2 (i:=d-1) (by omega)
  rw [Nat.sub_add_cancel hd,Nat.cast_pow,Nat.cast_one,div_one,← Real.rpow_natCast_mul
    (Nat.cast_nonneg d),Nat.cast_ofNat] at z
  exact z

#print axioms alTimePos
#print axioms alTabX
#print axioms alTabY
#print axioms alTabZ
#print axioms alTabJ
end Pairing.Work.Growth
