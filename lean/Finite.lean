import Main
import Mathlib.Tactic.LinearCombination
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace Arrival

def M (q : ℕ) := 2*q+1
def size (i : ℕ) : ℝ := (i:ℝ)+1
def geom (s : ℝ) (i j : ℕ) := (Nat.gcd (i+1) (j+1) : ℝ)^(2*s)
def kernel (s : ℝ) (i j : ℕ) := powN i s * powN j s * geom s i j
def v (s : ℝ) (q i : ℕ) := kernel s i (M q)
def edges (s : ℝ) (m : ℕ) :=
  2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then kernel s i j else 0
def quad (s : ℝ) (m : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i=j then 0 else w i*w j*geom s i j
def cross (m : ℕ) (w : ℕ → ℝ) :=
  (∑ i ∈ Finset.range m, w i)^2 - ∑ i ∈ Finset.range m, (w i)^2
def Q (s : ℝ) (q : ℕ) := quad s (M q) (fun i => v s q i * powN i s)
def E (s : ℝ) (q : ℕ) := edges s (M q) / M q * (cross (M q) (v s q) / (2*(q:ℝ)))
def along := atTop ⊓ 𝓟 {q : ℕ | Nat.Prime (q+1)}

lemma sizePos (i : ℕ) : 0 < size i := by unfold size; positivity
lemma pos (i : ℕ) (s : ℝ) : 0 < powN i s := by unfold powN; positivity
lemma vanish {r : ℝ} (hr : 0<r) : Tendsto (fun n => powN n r) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hr).comp
    (tendsto_atTop_mono (fun n : ℕ => (show (n:ℝ) ≤ size n by simp [size])) tendsto_natCast_atTop_atTop)
lemma topM : Tendsto M atTop atTop :=
  tendsto_atTop_mono (fun i => show i ≤ M i by unfold M; omega) tendsto_id
lemma square (s : ℝ) (i : ℕ) : powN i s ^ 2 = powN i (2*s) := by
  unfold powN
  rw [sq,← Real.rpow_add (by positivity : 0 < (i:ℝ)+1)]
  congr 1; ring
lemma cancel (s : ℝ) (i : ℕ) : powN i s * size i ^ s = 1 := by
  change size i ^ (-s)*size i^s = _
  rw [← Real.rpow_add (sizePos _),neg_add_cancel,Real.rpow_zero]
lemma castSize (i : ℕ) : (↑(i+1):ℝ) = size i := by simp [size]
lemma reduced (s : ℝ) (p : P) (d : ℕ) :
    geom s (dil d p.val.1) (dil d p.val.2) = size d ^ (2*s) := by
  simp only [geom,dil_succ,Nat.gcd_mul_left,show Nat.gcd (p.val.1+1) (p.val.2+1) = 1 from p.property,
    mul_one,castSize]
lemma edgeDil (s : ℝ) (p : P) (d : ℕ) :
    kernel s (dil d p.val.1) (dil d p.val.2) = powN p.val.1 s * powN p.val.2 s := by
  rw [kernel,reduced,powDil,powDil]
  have h : powN d s ^ 2 * size d ^ (2*s) = 1 := by rw [square,cancel]
  linear_combination (powN p.val.1 s * powN p.val.2 s) * h

def window (m : ℕ) (p : Pair) := p.1 < m ∧ p.2 < m
instance (m : ℕ) (p : Pair) : Decidable (window m p) := by unfold window; infer_instance
lemma finiteBox (F : Pair → ℝ) (m : ℕ) :
    HasSum (fun p => if window m p then F p else 0)
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F (i,j)) := by
  let s := Finset.range m ×ˢ Finset.range m
  have h := hasSum_sum_of_ne_finset_zero (s:=s) (L:=.unconditional Pair)
    (f := fun p => if window m p then F p else 0)
    (by intro p hp; simp only [s,Finset.mem_product,Finset.mem_range] at hp; exact ite_eq_right hp)
  rw [← Finset.sum_product]
  convert h using 1
  apply Finset.sum_congr rfl
  intro p hp
  exact (ite_eq_left (by simpa [window] using hp : window m p)).symm

lemma squareLimit {F : Pair → ℝ} {x : ℝ} (h : HasSum F x) :
    Tendsto (fun m => ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F (i,j)) atTop (𝓝 x) := by
  have r : Tendsto (fun m => Finset.range m ×ˢ Finset.range m) atTop (atTop : Filter (Finset Pair)) := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b.sup (fun p => max p.1 p.2) + 1)] with n hn
    intro p hp
    have le : max p.1 p.2 ≤ b.sup (fun p => max p.1 p.2) := Finset.le_sup (f := fun p : Pair => max p.1 p.2) hp
    simp only [Finset.mem_product,Finset.mem_range]
    omega
  simpa only [Function.comp_def,Finset.sum_product] using h.comp r

lemma sandwich {I : Type} {a : I → ℝ} {b : ℕ → I → ℝ} {v : ℕ → ℝ} {y : ℝ}
    (ha : HasSum a y) (hb : ∀ m, HasSum (b m) (v m))
    (bd : ∀ m i, 0 ≤ b m i ∧ b m i ≤ a i)
    (lim : ∀ i, Tendsto (fun m => b m i) atTop (𝓝 (a i))) :
    Tendsto v atTop (𝓝 y) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨s,hs⟩ := (Filter.Tendsto.eventually_const_lt hc ha).exists
    have t := tendsto_finsetSum (f := fun i m => b m i) s (fun i _ => lim i)
    filter_upwards [t.eventually_const_lt hs] with m hm
    exact hm.trans_le (((hb m).summable.sum_le_tsum s (fun i _ => (bd m i).1)).trans_eq (hb m).tsum_eq)
  · intro c hc
    exact Eventually.of_forall fun m => lt_of_le_of_lt (hasSum_le (fun i => (bd m i).2) (hb m) ha) hc
end Arrival
