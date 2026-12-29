import Residual
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

def w (a : ℝ) (i j : ℕ) := if i=j then 0 else kernel a i j
def row (a : ℝ) (f : ℕ → ℝ) (s : Finset ℕ) (i : ℕ) := ∑ j ∈ s,w a i j*f j
def Q (a : ℝ) (f : ℕ → ℝ) (s : Finset ℕ) := ∑ i ∈ s, f i * row a f s i
lemma sym (a : ℝ) (i j : ℕ) : w a i j=w a j i := by
  unfold w kernel;rw [Nat.gcd_comm,mul_comm];split_ifs <;> first | rfl | omega
lemma wn (a : ℝ) (i j : ℕ) : 0≤w a i j := by unfold w kernel;split <;> positivity
lemma w1 (ha : 0≤a) (hi : 0 < i) (hj : 0 < j) : w a i j ≤ 1 := by
  unfold w kernel;split
  · norm_num
  apply Real.rpow_le_one (by positivity) _ ha
  rw [div_le_one (by positivity),pow_two]
  exact mul_le_mul (by exact_mod_cast Nat.gcd_le_left j hi) (by exact_mod_cast Nat.gcd_le_right i hj) (by positivity) (by positivity)
lemma qeq (a : ℝ) (p q : ℕ) : Y p q a = Q a (B p q a) (box (p*q)) := by
  rw [Q,boxSum,← Fin.sum_univ_eq_sum_range,Y,shuffled]
  apply sum_congr rfl
  intro i _
  rw [row,boxSum,← Fin.sum_univ_eq_sum_range,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Board.off,W,f,b,B,w,Equiv.Perm.one_apply,Nat.add_right_cancel_iff,Fin.val_inj]
  by_cases e : i=j <;> simp [e] <;> ring
lemma splitQ {s t : Finset ℕ} (h : s⊆t) (f : ℕ → ℝ) (a : ℝ) :
    Q a f t = Q a f s + 2*(∑ i ∈ t \ s, f i * row a f s i) + Q a f (t \ s) := by
  have flip : (∑ i ∈ s, f i * row a f (t \ s) i) = (∑ i ∈ t \ s, f i*row a f s i) := by
    simp only [row,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym a j i]; ring
  have dec (i : ℕ) : row a f t i = row a f (t \ s) i + row a f s i := (sum_sdiff h).symm
  unfold Q
  rw [← sum_sdiff h]
  simp only [dec,mul_add,sum_add_distrib]
  rw [flip];ring
lemma splitPeak {s : Finset ℕ} (hi : i ∈ s) (f : ℕ → ℝ) (a : ℝ) :
    Q a f s = Q a f (s.erase i)+2*(f i*row a f (s.erase i) i) := by
  rw [splitQ (erase_subset i s),show s \ s.erase i = {i} by ext k;simp; aesop]
  simp [Q,row,w]
lemma stretch (hq : 0<q) (a : ℝ) (i j : ℕ) :
    w a (q*i) (q*j) = w a i j := by
  simp only [w,kernel,Nat.gcd_mul_left,mul_right_inj' hq.ne']
  split
  · rfl
  congr 1
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
lemma bU (hq : 0<q) (p i : ℕ) (a : ℝ) : B p q a (q*i) = B p 1 a i := by
  rw [B,B,kernel,kernel,mul_one,show 2*(p*q)=q*(2*p) by ring,Nat.gcd_mul_left]
  push_cast
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
lemma yU (hq : 0<q) (p : ℕ) (a : ℝ) : Q a (B p q a) (U p q) = Y p 1 a := by
  rw [qeq,mul_one,Q,Q,U,sum_image (fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hq e)]
  apply sum_congr rfl
  intro i _
  rw [row,row,sum_image (fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hq e)]
  simp only [stretch hq,bU hq]
lemma peakLink (hp : 0<p) (hq : 0<q) (ha : 0≤a) (i : ℕ) :
    w a i (p*q)*(p:ℝ)^a ≤ B p q a i := by
  unfold w;split
  · rw [zero_mul];exact bn _ _ _ _
  rw [B,kernel,kernel,← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
  have e : Nat.gcd i (p*q) ≤ Nat.gcd i (2*(p*q)) := by
    apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by positivity))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left _ _))
  apply Real.rpow_le_rpow (by positivity) _ ha
  by_cases z : i=0
  · simp [z]
  push_cast
  field_simp
  gcongr
#print axioms yU
end Pairing.Work
