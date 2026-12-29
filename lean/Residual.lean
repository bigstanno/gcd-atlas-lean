import Column
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

def sm (a : ℝ) (p : ℕ) := 1/(p:ℝ)^a
def transfer (a : ℝ) (p q : ℕ) := ((p:ℝ)/q)^a
variable {C : ℝ}
structure Reg (a C : ℝ) (p q : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  odd : 2<p
  lt : p<q
  lo : 2≤a
  hi : a≤3
  big : 32≤C
  s : S a≤C
  t : transfer a p q≤C*Pairing.scale a p
lemma Reg.cp (h : Reg a C p q) : 0<C := by linarith [h.big]
lemma Reg.sp (h : Reg a C p q) : 1≤S a := S1 (by linarith [h.lo])
lemma Reg.ap (h : Reg a C p q) : 1<a := by linarith [h.lo]
lemma Reg.tn (h : Reg a C p q) : 0≤transfer a p q := by unfold transfer;positivity
lemma Reg.small (h : Reg a C p q) :
    sm a q ≤ sm a p ∧ sm a p ≤ Pairing.scale a p ∧ Pairing.scale a p ^ 2 ≤ sm a p := by
  have pp : (1:ℝ)≤p := by exact_mod_cast h.hp.pos
  have pos : (0:ℝ)<p := by linarith
  unfold sm Pairing.scale
  rw [one_div,one_div,← Real.rpow_neg pos.le,← Real.rpow_neg (Nat.cast_nonneg q),
      pow_two,← Real.rpow_add pos]
  exact ⟨Real.rpow_le_rpow_of_nonpos pos (by exact_mod_cast h.lt.le) (by linarith [h.lo]),
    Real.rpow_le_rpow_of_exponent_le pp (by linarith),
    Real.rpow_le_rpow_of_exponent_le pp (by linarith [h.lo])⟩
lemma coreLe (ha : 1<a) (p : ℕ) : ∑ i ∈ core p,c a i ≤ S a :=
  (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => cn a i)).trans (cBound ha p)
lemma Reg.tail (h : Reg a C p q) :
    trunc q a (S a) + sm a q ≤ 18 * Pairing.scale a p := by
  have q0 : (0:ℝ)<q := by exact_mod_cast h.hq.pos
  have p0 : (0:ℝ)<p := by exact_mod_cast h.hp.pos
  have sc := Real.rpow_le_rpow_of_nonpos p0 (show (p:ℝ)≤q by exact_mod_cast h.lt.le) (show 1-a≤0 by linarith [h.lo])
  have h2 : (2:ℝ)^a ≤ 8 := by
    convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h.hi using 1;norm_num
  have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show -a≤0 by linarith [h.lo])
  rw [Real.rpow_zero] at h3
  have sl : 0<S a := by linarith [h.sp]
  have dx : S a * D a ≤ 9 := by
    rw [D,← mul_div_assoc,div_le_iff₀ (mul_pos (by linarith [h.lo]) sl)]
    linarith only [mul_le_mul_of_nonneg_right (show (2:ℝ)^a+2^(-a) ≤ 9*(a-1) by linarith [h.lo]) sl.le]
  have ds := mul_le_mul_of_nonneg_right dx (Real.rpow_nonneg q0.le (1-a))
  have z := (parity h.lo h.hi h.hq.pos).2
  have t := h.small.1.trans h.small.2.1
  unfold sm Pairing.scale at t ⊢
  unfold Pairing.scale at z
  simp only [div_eq_mul_inv] at t z ⊢
  linarith only [t,z,ds,sc]
lemma Reg.otherSum (h : Reg a C p q) :
    ∑ i ∈ other p q,B p q a i = (∑ i ∈ R p q,B p q a i) + transfer a p q * ∑ i ∈ core q,c a i := by
  rw [← sum_sdiff (vsub h.hp.pos h.hq h.lt),vSum h.hp.pos h.hq];rfl
lemma Reg.massUp (h : Reg a C p q) :
    ∑ i ∈ other p q,B p q a i ≤ (1+C)*C*Pairing.scale a p := by
  rw [h.otherSum]
  have g := (h.small.1.trans h.small.2.1)
  have w := (rBound h.hp h.hq h.lt h.ap).trans (mul_le_mul g h.s (by linarith [h.sp]) (by unfold Pairing.scale;positivity))
  have u := mul_le_mul h.t ((coreLe h.ap q).trans h.s) (sum_nonneg fun i _ => cn a i) (h.tn.trans h.t)
  linarith only [w,u]
theorem residualLoss (h : Reg a C p q) :
    |remain p q a (S a)-S a*transfer a p q| ≤ 18*C*sm a p := by
  rw [restId h.hp h.odd h.hq.pos,h.otherSum,abs_le]
  have g := sum_nonneg (s:=R p q) fun i _ => bn p q a i
  have t := mul_le_mul_of_nonneg_left (coreLe h.ap q) h.tn
  have w := (rBound h.hp h.hq h.lt h.ap).trans (mul_le_mul h.small.1 h.s (by linarith [h.sp]) (by unfold sm;positivity))
  constructor
  · rw [coreSum h.hq (h.odd.trans h.lt)]
    have v := mul_le_mul_of_nonneg_left h.tail h.tn
    have s := mul_le_mul_of_nonneg_right h.t (by unfold Pairing.scale;positivity : 0≤Pairing.scale a p)
    have z := mul_le_mul_of_nonneg_left h.small.2.2 h.cp.le
    unfold sm at v z ⊢
    linarith only [g,v,s,z]
  linarith only [t,w,mul_nonneg h.cp.le (by unfold sm;positivity : 0≤sm a p)]
#print axioms residualLoss
end Pairing.Work
