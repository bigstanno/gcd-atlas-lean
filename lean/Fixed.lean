import Raw
open Set
namespace Atlas.Euler
abbrev Bin := ℕ × ℕ
def D : ℕ := 10^26
def divB (p : Bin) (i : ℕ) : Bin := (p.1 / i, p.2 / i + 1)
def step (x y : ℕ) := (y + x/y)/2
def quick (x : ℕ) :=
  let a := 2^(x.log2/2+1)
  let b := step x (step x (step x (step x (step x (step x (step x a))))))
  if b*b ≤ x ∧ x < (b+1)*(b+1) then b else x.sqrt
lemma quick_eq (x : ℕ) : quick x = x.sqrt := by
  unfold quick
  dsimp only
  split
  · next h => exact le_antisymm (Nat.le_sqrt.mpr h.1) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h.2))
  · rfl
def sqrtB (p : Bin) : Bin := (quick p.1,quick p.2+1)
def prodB (p q : Bin) : Bin := (p.1*q.1,p.2*q.2)
def sumB (p q : Bin) : Bin := (p.1+q.1,p.2+q.2)
def holds (p : Bin) (x : ℝ) := Box x p.1 p.2
variable {p q : Bin} {x y : ℝ}
lemma holds.divB (h : holds p x) {i : ℕ} (hi : 0 < i) :
    holds (divB p i) (x/i) := by
  have pos : (0:ℝ) < i := by positivity
  constructor
  · apply (le_div_iff₀ pos).2
    exact le_trans (by change (↑(p.1/i):ℝ)*i ≤ ↑p.1; exact_mod_cast Nat.div_mul_le_self _ _) h.lower
  · apply (div_le_iff₀ pos).2
    apply le_trans h.upper
    change (p.2:ℝ) ≤ ↑(p.2/i+1)*i
    exact_mod_cast (Nat.lt_mul_div_succ p.2 hi).le.trans_eq (mul_comm _ _) 
lemma holds.sqrtB (h : holds p (x*x)) (hx : 0 ≤ x) : holds (sqrtB p) x := by
  have l : (↑p.1.sqrt:ℝ)*p.1.sqrt ≤ ↑p.1 := by exact_mod_cast Nat.sqrt_le _
  have u : (p.2:ℝ) < ↑(p.2.sqrt+1)*↑(p.2.sqrt+1) := by exact_mod_cast Nat.lt_succ_sqrt _
  simp only [holds,Euler.sqrtB,quick_eq]
  constructor <;> nlinarith [h.lower,h.upper,show (0:ℝ) ≤ ↑(p.2.sqrt+1) by positivity]
lemma holds.prodB (h : holds p x) (g : holds q y) : holds (prodB p q) (x*y) := by
  simpa only [holds,Euler.prodB,Nat.cast_mul] using Box.mul h g (by positivity) (by positivity)
lemma holds.sumB (h : holds p x) (g : holds q y) : holds (sumB p q) (x+y) := by
  simpa only [holds,Euler.sumB,Nat.cast_add] using Box.add h g
lemma pointB (n : ℕ) : holds (n,n) n := Box.point _

def powerB (i : ℕ) : ℕ → ℕ → Bin
  | 0, a => divB (D,D) (i^a)
  | d+1,a => sqrtB (divB (prodB (D,D) (powerB i d (a%2^d))) (i^(a/2^d)))
noncomputable def dyadic (a d : ℕ) := (a:ℝ)/2^d
lemma powOk {i : ℕ} (hi : 0 < i) (d a : ℕ) :
    holds (powerB i d a) (D*f (dyadic a d) i) := by
  have ip : (0:ℝ) < i := by positivity
  induction d generalizing a with
  | zero =>
    simpa [powerB,dyadic,f,Real.rpow_neg ip.le,div_eq_mul_inv] using
      (pointB D).divB (pow_pos hi a)
  | succ d ih =>
    rw [powerB]
    refine holds.sqrtB ?_ (by unfold f; positivity)
    have h := ((pointB D).prodB (ih (a%2^d))).divB (pow_pos hi (a/2^d))
    have id : -dyadic a (d+1) + -dyadic a (d+1) =
        -dyadic (a%2^d) d - ↑(a/2^d) := by
      have eq : (2:ℝ)^d*↑(a/2^d)+↑(a%2^d) = a := by exact_mod_cast Nat.div_add_mod a (2^d)
      unfold dyadic
      rw [pow_succ]
      field_simp
      nlinarith
    convert h using 1
    unfold f
    rw [mul_mul_mul_comm,← Real.rpow_add ip,id,Real.rpow_sub ip,Real.rpow_natCast,Nat.cast_pow]
    ring
end Atlas.Euler
