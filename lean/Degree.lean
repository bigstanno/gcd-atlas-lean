import FourBounds
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

-- Reuse the bijection and box lemmas of Study12/Primitive and Study14/Finite.
abbrev Pair := ℕ × ℕ
def prim (p : Pair) := Nat.gcd (p.1+1) (p.2+1) = 1
abbrev P := {p : Pair // prim p}
def dil (d i : ℕ) := (d+1)*(i+1)-1
@[simp] lemma dil_succ (d i : ℕ) : dil d i + 1 = (d+1)*(i+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
def scale (d : ℕ) (p : Pair) : Pair := (dil d p.1,dil d p.2)

def splitPair : P × ℕ ≃ Pair := by
  apply Equiv.ofBijective (fun q => scale q.2 q.1.val)
  constructor
  · rintro ⟨⟨⟨a,b⟩,hp⟩,d⟩ ⟨⟨⟨c,e⟩,hq⟩,k⟩ eq
    change Nat.gcd (a+1) (b+1) = 1 at hp
    change Nat.gcd (c+1) (e+1) = 1 at hq
    have h := congrArg (fun p : Pair => Nat.gcd (p.1+1) (p.2+1)) eq
    simp [scale,Nat.gcd_mul_left,hp,hq] at h
    subst k
    have ha := congrArg (fun p : Pair => p.1+1) eq
    have hb := congrArg (fun p : Pair => p.2+1) eq
    simp [scale] at ha hb
    simp [ha,hb]
  · rintro ⟨a,b⟩
    let d := Nat.gcd (a+1) (b+1)
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have ha : (a+1)/d - 1 + 1 = (a+1)/d :=
      Nat.sub_add_cancel (Nat.div_pos (Nat.gcd_le_left _ (by omega)) hd)
    have hb : (b+1)/d - 1 + 1 = (b+1)/d :=
      Nat.sub_add_cancel (Nat.div_pos (Nat.gcd_le_right _ (by omega)) hd)
    refine ⟨(⟨((a+1)/d-1,(b+1)/d-1),?_⟩,d-1),?_⟩
    · simp only [prim,ha,hb]
      exact Nat.gcd_div_gcd_div_gcd_of_pos_left (by omega)
    · apply Prod.ext <;> apply Nat.succ.inj <;>
        simp only [scale,Nat.succ_eq_add_one,dil_succ,ha,hb,Nat.sub_add_cancel hd]
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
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

def unitEdge (a : ℝ) (z : Pair) := reduced z * invPair z ^ a
def pieces (a : ℝ) (n : ℕ) (z : P) :=
  if z.val.2 < z.val.1 then 2*((n/(z.val.1+1):ℕ):ℝ)*invPair z.val^a else 0
lemma degreeId (a : ℝ) (p q : ℕ) :
    HasSum (pieces a (m p q)) (total (W p q a)) := by
  let n := m p q
  let L : Pair → ℝ := fun z => if z.2 < z.1 then kernel a (z.1+1) (z.2+1) else 0
  have row : total (W p q a) = 2*∑ i ∈ range n,∑ j ∈ range n,L (i,j) := by
    have e (i j : Fin n) : Board.off (W p q a) i j = L (i.val,j.val)+L (j.val,i.val) := by
      have sym : kernel a (i.val+1) (j.val+1) = kernel a (j.val+1) (i.val+1) := by
        rw [kernel,kernel,Nat.gcd_comm,mul_comm]
      rcases lt_trichotomy i j with h|h|h
      · simp [Board.off,W,L,h.ne,show i.val < j.val from h,show ¬j.val < i.val by omega,sym]
      · simp [L,Board.off,h]
      · simp [Board.off,W,L,h.ne',show j.val < i.val from h,show ¬i.val < j.val by omega]
    change (∑ i : Fin n,∑ j : Fin n,Board.off (W p q a) i j) = _
    simp only [e,sum_add_distrib]
    rw [sum_comm (f:=fun i j : Fin n => L (j.val,i.val)),← two_mul]
    simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [row]
  have h := splitPair.hasSum_iff.mpr ((finiteBox L n).mul_left 2)
  apply h.prod_fiberwise
  intro z
  let c := if z.val.2 < z.val.1 then 2*invPair z.val^a else 0
  have t : HasSum (fun d : ℕ => if d < n/(z.val.1+1) then c else 0) (pieces a n z) := by
    have b := hasSum_sum_of_ne_finset_zero (s := range (n/(z.val.1+1)))
      (f := fun d => if d < n/(z.val.1+1) then c else 0)
      (L := .unconditional ℕ) (by intro i hi; simp [show ¬i < n/(z.val.1+1) by simpa using hi])
    convert b using 1
    rw [sum_ite_of_true (by intro i hi; exact mem_range.mp hi),sum_const,card_range,nsmul_eq_mul]
    unfold pieces c
    split <;> ring
  apply t.congr_fun
  intro d
  change 2 * (if window n (scale d z.val) then L (scale d z.val) else 0) = _
  have cmp : dil d z.val.2 < dil d z.val.1 ↔ z.val.2 < z.val.1 := by
    rw [← Nat.add_lt_add_iff_right (k := 1),dil_succ,dil_succ]; simp
  have fits : dil d z.val.1 < n ↔ d < n/(z.val.1+1) := by
    change dil d z.val.1 + 1 ≤ n ↔ d+1 ≤ _
    rw [dil_succ,Nat.le_div_iff_mul_le (by omega)]
  have kd : kernel a (dil d z.val.1+1) (dil d z.val.2+1) = invPair z.val^a := by
    rw [kernel,dil_succ,dil_succ,Nat.gcd_mul_left,show Nat.gcd _ _ = 1 from z.property,mul_one]
    congr 1
    unfold invPair pair Coef.j
    push_cast
    field_simp
  simp only [window,L,scale,cmp,kd,c]
  split_ifs <;> first | ring1 | omega

def fees (z : P) := 2 * pair z.val ^ (-(2:ℝ))
def fee := ∑' z, fees z
theorem degreeLoss (ha : 2≤a) (hu : a≤3) (hm : 0 < m p q) :
    0 ≤ (m p q:ℝ)*(E a - F p q a) ∧ (m p q:ℝ)*(E a-F p q a) ≤ fee := by
  have hs : Function.support (unitEdge a) ⊆ {z : Pair | prim z} := by
    intro z hz
    by_contra h
    have fail : ¬ (z.1+1).Coprime (z.2+1) := h
    exact hz (by simp [unitEdge,reduced,fail])
  have u : HasSum (unitEdge a ∘ (Subtype.val : P → Pair)) (E a) :=
    (hasSum_subtype_iff_of_support_subset hs).mpr (edgeN.summ ha hu).hasSum
  have h := (u.mul_left (m p q:ℝ)).sub (degreeId a p q)
  have fs : Summable fees := (sm2.subtype prim).mul_left 2
  rw [F,mul_sub,mul_div_cancel₀ _ (by positivity : (m p q:ℝ)≠0)]
  suffices v : ∀ z : P, 0 ≤ (m p q:ℝ) * unitEdge a z.val - pieces a (m p q) z ∧
      (m p q:ℝ) * unitEdge a z.val - pieces a (m p q) z ≤ fees z by
    refine ⟨HasSum.nonneg (fun z => (v z).1) h, ?_⟩
    exact sub_nonneg.mp (HasSum.nonneg (fun z => sub_nonneg.mpr (v z).2) (fs.hasSum.sub h))
  intro z
  let n := m p q
  let i := z.val.1
  have pos := jp i
  have pos2 : 0<pair z.val := by linarith [pair1 z.val]
  have vp : 0 < invPair z.val^a := Real.rpow_pos_of_pos (edgeN.bp _) _
  have cmp : invPair z.val^a ≤ pair z.val ^ (-(2:ℝ)) := by
    rw [invPair,one_div,Real.inv_rpow pos2.le,← Real.rpow_neg pos2.le]
    exact Real.rpow_le_rpow_of_exponent_le (pair1 z.val) (by linarith)
  have cop : (z.val.1+1).Coprime (z.val.2+1) := z.property
  by_cases h : z.val.2 < z.val.1
  · simp only [unitEdge,reduced,ite_eq_left (And.intro h cop),pieces,ite_eq_left h,fees]
    have low : ((n/(i+1):ℕ):ℝ)*Coef.j i ≤ n := by
      rw [Coef.j,← Nat.cast_add_one];exact_mod_cast Nat.div_mul_le_self _ _
    have hi : (n:ℝ) < Coef.j i * (((n/(i+1):ℕ):ℝ)+1) := by
      rw [Coef.j,← Nat.cast_add_one];exact_mod_cast Nat.lt_mul_div_succ n (Nat.succ_pos i)
    have l := mul_le_mul_of_nonneg_right ((le_div_iff₀ pos).mpr low) vp.le
    have k := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).mpr (hi.trans_eq (mul_comm _ _))).le vp.le
    change 0 ≤ (n:ℝ)*(2/Coef.j i*_) - 2*((n/(i+1):ℕ):ℝ)*_ ∧ (n:ℝ)*(2/Coef.j i*_) - 2*((n/(i+1):ℕ):ℝ)*_ ≤ _
    simp only [div_eq_mul_inv] at l k ⊢
    constructor <;> linarith only [l,k,cmp]
  simp only [unitEdge,reduced,ite_eq_right (fun e => h e.1 : ¬(z.val.2 < z.val.1 ∧ (z.val.1+1).Coprime (z.val.2+1))),pieces,ite_eq_right h,fees,zero_mul,mul_zero,sub_zero]
  exact ⟨le_rfl,by positivity⟩
#print axioms degreeLoss
end Pairing.Work
