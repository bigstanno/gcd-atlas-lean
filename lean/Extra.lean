import Geometry
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

variable {C : ℝ}
lemma sepLink (hp : p.Prime) (hi : 0 < i) (hj : 0 < j) (di : p ∣ i) (dj : ¬p ∣ j)
    (ha : 0≤a) : w a i j ≤ sm a p := by
  have gp := Nat.gcd_pos_of_pos_left j hi
  have div := Nat.gcd_dvd_left i j
  have pd : p ∣ i / Nat.gcd i j := by
    have t : p ∣ Nat.gcd i j * (i/Nat.gcd i j) := by rwa [Nat.mul_div_cancel' div]
    exact (hp.dvd_mul.mp t).resolve_left (fun h => dj (dvd_trans h (Nat.gcd_dvd_right _ _)))
  have l := Nat.le_of_dvd (Nat.div_pos (Nat.gcd_le_left j hi) gp) pd
  have r := (Nat.mul_le_mul_left (Nat.gcd i j) l).trans_eq (Nat.mul_div_cancel' div)
  have pp := hp.pos
  rw [w,ite_eq_right (show i≠j by rintro rfl;contradiction),kernel,sm,← Real.one_rpow a,
    ← Real.div_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ ha
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_two,mul_right_comm]
  exact mul_le_mul (by exact_mod_cast r) (by exact_mod_cast Nat.gcd_le_right i hj)
    (by positivity) (by positivity)
lemma unroll (h : Reg a C p q) (i : ℕ) :
    row a (B p q a) (U p q) i = (∑ j ∈ core p,w a i (q*j)*c a j) + w a i (p*q)*(p:ℝ)^a := by
  rw [row,U,sum_image (fun i _ j _ e => Nat.eq_of_mul_eq_mul_left h.hq.pos e),
    ← sum_erase_add _ _ (pmem h.hp.pos),mul_comm q p,pk h.hp.pos h.hq.pos]
  congr 1
  exact sum_congr rfl fun j hj => by rw [mainWeight h.hp h.hq.pos hj]
def inn (a : ℝ) (p q i : ℕ) := ∑ j ∈ core p,w a i (q*j)*c a j
lemma inner (h : Reg a C p q) (hi : 0 < i) {b : ℝ} (hb : 0≤b)
    (e : ∀ j ∈ core p,w a i (q*j) ≤ b) : inn a p q i ≤ b*C := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ((coreLe h.ap p).trans h.s) hb)
  rw [mul_sum]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (e j hj) (cn a j)
lemma vInner (h : Reg a C p q) (hi : i ∈ V p q) : inn a p q i ≤ sm a p * C := by
  obtain ⟨x,_,u⟩ := (inV h.hp.pos h.hq h.lt).mp hi
  have y := (mem_Ico.mp x).1
  apply inner h y (by unfold sm;positivity)
  intro j hj
  have n : ¬ p ∣ q := fun d => (Nat.prime_dvd_prime_iff_eq h.hp h.hq).mp d |>.not_lt h.lt
  have nd : ¬p ∣ q*j := fun d => coreDiv hj ((h.hp.dvd_mul.mp d).resolve_left n)
  exact sepLink h.hp y (Nat.mul_pos h.hq.pos (mem_Ico.mp (mem_erase.mp hj).2).1) u nd (by linarith [h.lo])
lemma rInner (h : Reg a C p q) (hi : i ∈ R p q) : inn a p q i ≤ 1*C := by
  have x := (mem_Ico.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).1
  apply inner h x zero_le_one
  intro j hj
  exact w1 (by linarith [h.lo]) x (Nat.mul_pos h.hq.pos (mem_Ico.mp (mem_erase.mp hj).2).1)
lemma mixed (h : Reg a C p q) :
    ∑ i ∈ other p q,B p q a i * inn a p q i ≤ 2*C^2*sm a p := by
  have up (s : Finset ℕ) (b : ℝ) (hb : 0≤b)
      (u : ∀ i ∈ s,inn a p q i ≤ b*C) (t : ℝ) (r : ∑ i ∈ s,B p q a i ≤ t) :
      ∑ i ∈ s,B p q a i * inn a p q i ≤ t*(b*C) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right r (mul_nonneg hb h.cp.le))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (u i hi) (bn _ _ _ _)
  have v : ∑ i ∈ V p q,B p q a i ≤ C := by
    rw [vSum h.hp.pos h.hq]
    have t : transfer a p q ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one (by exact_mod_cast h.hq.pos : (0:ℝ)<q)).mpr (by exact_mod_cast h.lt.le))
      (by linarith [h.lo])
    exact (mul_le_of_le_one_left (sum_nonneg fun i _ => cn a i) t).trans ((coreLe h.ap q).trans h.s)
  have r := (rBound h.hp h.hq h.lt h.ap).trans (mul_le_mul h.small.1 h.s (by linarith [h.sp]) (by unfold sm;positivity))
  rw [← sum_sdiff (vsub h.hp.pos h.hq h.lt)]
  have z := up _ 1 zero_le_one (fun _ => rInner h) _ r
  have y := up _ (sm a p) (by unfold sm;positivity) (fun _ => vInner h) _ v
  unfold R at z
  unfold other
  linarith only [z,y]

def extraK (C : ℝ) := 4*C^2 + 3*((1+C)*C)^2
lemma rowNN (a : ℝ) (p q i : ℕ) (s : Finset ℕ) : 0≤row a (B p q a) s i :=
  sum_nonneg fun j _ => mul_nonneg (wn _ _ _) (bn _ _ _ _)
theorem extraLoss (h : Reg a C p q) :
    0 ≤ Y p q a-Y p 1 a ∧ Y p q a-Y p 1 a ≤ extraK C * sm a p := by
  let s := other p q
  let b := B p q a
  let z := ∑ i ∈ s,b i
  have g : U p q ⊆ box (p*q) := fun i hi => ((inU h.hq.pos).mp hi).1
  rw [qeq,splitQ g,yU h.hq.pos]
  have x : 0 ≤ ∑ i ∈ s,b i * row a b (U p q) i :=
    sum_nonneg fun i _ => mul_nonneg (bn _ _ _ _) (rowNN _ _ _ _ _)
  have y : 0 ≤ Q a b s := sum_nonneg fun i _ => mul_nonneg (bn _ _ _ _) (rowNN _ _ _ _ _)
  have ap : 0≤a := by linarith [h.lo]
  have e : Q a b s ≤ z^2 := by
    rw [pow_two]
    change _ ≤ (∑ i ∈ s,b i)*z
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (bn _ _ _ _)
    exact sum_le_sum fun j hj => mul_le_of_le_one_left (bn _ _ _ _)
      (w1 ap (mem_Ico.mp (Finset.mem_sdiff.mp hi).1).1 (mem_Ico.mp (Finset.mem_sdiff.mp hj).1).1)
  have f : (∑ i ∈ s,b i * row a b (U p q) i) ≤ 2*C^2*sm a p+z^2 := by
    apply le_trans _ (add_le_add (mixed h) (le_refl (z^2)))
    rw [pow_two]
    change _ ≤ (∑ i ∈ s,b i * inn a p q i) + (∑ i ∈ s,b i)*z
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (bn _ _ _ _)
    rw [unroll h]
    exact add_le_add le_rfl ((peakLink h.hp.pos h.hq.pos ap i).trans
      (single_le_sum (f:=b) (fun i _ => bn _ _ _ _) hi))
  have l : z^2 ≤ ((1+C)*C)^2*sm a p := by
    have nn : 0 ≤ z := sum_nonneg fun i _ => bn _ _ _ _
    apply (pow_le_pow_left₀ nn h.massUp 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h.small.2.2 (sq_nonneg _)
  change 0 ≤ Y p 1 a + 2*(∑ i ∈ s,b i * row a b (U p q) i) + Q a b s - _ ∧
    Y p 1 a + 2*(∑ i ∈ s,b i * row a b (U p q) i) + Q a b s - _ ≤ _
  unfold extraK
  constructor <;> linarith only [x,y,e,f,l]
#print axioms extraLoss
end Pairing.Work
