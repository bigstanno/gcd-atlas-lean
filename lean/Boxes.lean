import Study12
open Set
noncomputable section
namespace Atlas

structure Box (x l h : ℝ) : Prop where
  lower : l ≤ x
  upper : x ≤ h

namespace Box
variable {x y a b c d : ℝ}
lemma add (f : Box x a b) (g : Box y c d) : Box (x+y) (a+c) (b+d) :=
  ⟨add_le_add f.lower g.lower,add_le_add f.upper g.upper⟩
lemma sub (f : Box x a b) (g : Box y c d) : Box (x-y) (a-d) (b-c) :=
  ⟨sub_le_sub f.lower g.upper,sub_le_sub f.upper g.lower⟩
lemma mul (f : Box x a b) (g : Box y c d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Box (x*y) (a*c) (b*d) :=
  ⟨mul_le_mul f.lower g.lower hc (ha.trans f.lower),
   mul_le_mul f.upper g.upper (hc.trans g.lower) (ha.trans (f.lower.trans f.upper))⟩
lemma div (f : Box x a b) (g : Box y c d) (ha : 0 ≤ a) (hc : 0 < c) :
    Box (x/y) (a/d) (b/c) :=
  ⟨div_le_div₀ (ha.trans f.lower) f.lower (hc.trans_le g.lower) g.upper,
   div_le_div₀ (ha.trans (f.lower.trans f.upper)) f.upper hc g.lower⟩
lemma point (x : ℝ) : Box x x x := ⟨le_rfl,le_rfl⟩

def dy (s : ℝ) := (2:ℝ)^(-s)
lemma dyStep {s t k : ℝ} (f : Box (dy t) a b)
    (id : 2*s=t+k) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {v : ℝ} (hv : (2:ℝ)^k=v) (hv' : 0<v) (l : c*c*v ≤ a) (h : b ≤ d*d*v) :
    Box (dy s) c d := by
  have eq : dy s * dy s * v = dy t := by
    unfold dy
    rw [← hv,← Real.rpow_add (by norm_num : (0:ℝ)<2),
      ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1; linarith
  have p : 0 < dy s := by unfold dy; positivity
  have j := (mul_le_mul_iff_left₀ hv').mp ((l.trans f.lower).trans_eq eq.symm)
  have q := (mul_le_mul_iff_left₀ hv').mp (eq.trans_le (f.upper.trans h))
  constructor <;> nlinarith
lemma dyZero : Box (dy 0) 1 1 := by simp [dy]; exact point _

def raw (s : ℝ) := ∑' n, term s n
lemma cEq (s : ℝ) :
    numerator s =
    zetaPos (2*s)*zetaPos (2*s)*zetaPos (2*s)/zetaPos (4*s)*
      (1/(dy s*dy s)+(1-dy s*dy s)*(3-dy s*dy s)/(1+dy s*dy s)) +
      3*zetaPos (2*s) - zetaPos (2*s)*(dy s*dy s+1/(dy s*dy s)) := by
  unfold numerator dy
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),show -s + -s = -2*s by ring]
  ring
lemma yEq (s : ℝ) : denominator s =
    2*raw s/zetaPos (2*s+1) * (1/dy s+dy s)/(1-s) := by
  unfold denominator mass raw dy term harmonic
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),one_div,inv_inv]
end Box
end Atlas
