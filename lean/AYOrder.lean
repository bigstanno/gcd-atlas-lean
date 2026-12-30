import AEScore

/- A finite integer certificate for strict positivity of a signed Dirichlet
   polynomial at every positive exponent. Only the products use computation.
   The proof propagates a lower bound between consecutive log denominators. -/
namespace Seven
open Real
set_option maxHeartbeats 1800000
abbrev Row := ℕ × ℕ × ℕ

def pass (d p r u v : ℕ) : List Row → Bool
  | [] => decide (p = r ∧ u = v)
  | (e,b,c)::xs => decide (d < e ∧ v * e^r ≤ u * e^p) &&
      pass e (p+b) (r+c) (u*e^c) (v*e^b) xs

def accepts : List Row → Bool
  | (d,b,c)::xs => decide (0 < d ∧ c < b ∧ xs ≠ []) && pass d b c (d^c) (d^b) xs
  | [] => false

noncomputable section
def atom (a : ℝ) (d : ℕ) := ((d:ℝ)⁻¹)^a
def total (a : ℝ) : List Row → ℝ
  | [] => 0
  | (d,b,c)::xs => ((b:ℝ)-c)*atom a d + total a xs

def hinge (d p r u v : ℕ) := ((p:ℝ)-r) * log d + log u - log v
def credit (a : ℝ) (d p r u v : ℕ) :=
  atom a d * (((p:ℝ)-r) + a*hinge d p r u v)

private theorem move {a D C z f g : ℝ} (ha : 0 < a) (hz : 0 < z) (hg : 0 < g)
    (e : f = g * exp (z*a)) (h : 0 ≤ D) (k : 0 ≤ D + C*z) :
    g * (C + a*(D+C*z)) ≤ f * (C + a*D) ∧
    (0 < C → g * (C + a*(D+C*z)) < f * (C + a*D)) := by
  have inc : g < f := by
    rw [e]
    exact lt_mul_of_one_lt_right hg (one_lt_exp_iff.mpr (by positivity))
  have lo : g * (z*a+1) < f := by
    rw [e]
    exact mul_lt_mul_of_pos_left (add_one_lt_exp (by positivity)) hg
  have hi : f * (-(z*a)+1) < g := by
    have t := mul_lt_mul_of_pos_left
      (add_one_lt_exp (show -(z*a) ≠ 0 by exact neg_ne_zero.mpr (by positivity)))
      (hg.trans inc)
    rwa [show f * exp (-(z*a)) = g by rw [e,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]] at t
  have s (cp : 0 < C) : g * (C + a*(D+C*z)) < f * (C + a*D) := by
    linarith only [mul_lt_mul_of_pos_left lo cp,
      mul_le_mul_of_nonneg_left inc.le (mul_nonneg ha.le h)]
  refine ⟨?_,s⟩
  rcases lt_or_ge 0 C with cp|cn
  · exact (s cp).le
  linarith only [mul_le_mul_of_nonpos_left hi.le cn,
    mul_le_mul_of_nonneg_left inc.le (mul_nonneg ha.le k)]

private theorem atomEq (a : ℝ) {d : ℕ} (hd : 0 < d) :
    atom a d = exp (-(log d)*a) := by
  rw [atom,rpow_def_of_pos (by positivity),log_inv]

private theorem chain {a : ℝ} (ha : 0 < a)
    {d p r u v : ℕ} {xs : List Row}
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (bal : 0 ≤ hinge d p r u v) (ok : pass d p r u v xs = true) :
    0 ≤ credit a d p r u v + total a xs ∧
    (r < p → xs ≠ [] → 0 < credit a d p r u v + total a xs) := by
  induction xs generalizing d p r u v with
  | nil =>
    simp only [pass,decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [credit,hinge,total]
  | cons row xs ih =>
    obtain ⟨e,b,c⟩ := row
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lt,h⟩,tail⟩ := ok
    have he := hd.trans lt
    have next : 0 ≤ hinge e p r u v := by
      have le : (v:ℝ)*e^r ≤ (u:ℝ)*e^p := by exact_mod_cast h
      have w := log_le_log (by positivity) le
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow] at w
      unfold hinge
      linarith
    have same : hinge e (p+b) (r+c) (u*e^c) (v*e^b) = hinge e p r u v := by
      simp only [hinge,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow]
      ring
    have rest := (ih he (by positivity) (by positivity) (next.trans same.ge) tail).1
    have shift : hinge e p r u v =
        hinge d p r u v + ((p:ℝ)-r)*(log e-log d) := by unfold hinge; ring
    have jump : atom a d = atom a e * exp ((log e - log d)*a) := by
      rw [atomEq a hd,atomEq a he,← exp_add]
      congr 1
      ring
    have cmp := move ha (sub_pos.mpr (log_lt_log (by positivity) (by exact_mod_cast lt)))
      (show 0 < atom a e by rw [atomEq a he]; positivity) jump bal (next.trans shift.le)
    rw [← shift] at cmp
    rw [total]
    unfold credit at rest ⊢
    rw [same,Nat.cast_add,Nat.cast_add] at rest
    constructor
    · linarith only [rest,cmp.1]
    · intro rp _
      linarith only [rest,cmp.2 (sub_pos.mpr (by exact_mod_cast rp))]

theorem certified {xs : List Row} (ok : accepts xs = true) {a : ℝ} (ha : 0 < a) :
    0 < total a xs := by
  match xs with
  | [] => simp [accepts] at ok
  | (d,b,c)::ys =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hd,lt,ne⟩,tail⟩ := ok
    have z : hinge d b c (d^c) (d^b) = 0 := by
      simp only [hinge,Nat.cast_pow,log_pow]
      ring
    have t := (chain ha hd (by positivity) (by positivity) z.ge tail).2 lt ne
    rw [total]
    simpa only [credit,z,mul_zero,add_zero,mul_comm (atom a d)] using t

#print axioms certified
end
end Seven
