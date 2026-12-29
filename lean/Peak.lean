import Cutoff
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

def peak (a : ℝ) (i : ℕ) := c a i * (1/(i:ℝ)^a)
lemma pkEq (a : ℝ) (i : ℕ) : peak a (i+1) = one i * peakB i ^ a := by
  have u := (colN.bp i).le
  have w : peakB i = colB i * (1/Coef.j i) := by unfold peakB colB;ring
  rw [peak,cv,w,Real.mul_rpow u (one_div_nonneg.mpr (jp _).le),Real.div_rpow zero_le_one (jp _).le,
    Real.one_rpow,Coef.j,Nat.cast_add_one,mul_assoc]
lemma cutSolo (hp : 0<p) (ha : 5/2≤a) (hu : a≤3) :
    0 ≤ val peakB one a - ∑ i ∈ core p,peak a i ∧
    val peakB one a - ∑ i ∈ core p,peak a i ≤ sm a p * cap1 := by
  let f := fun i => one i * peakB i^a
  let u := (range (2*p-1)).erase (p-1)
  have eq : (∑ i ∈ core p,peak a i) = ∑ i ∈ u, f i := by
    rw [core,sum_erase_eq_sub (pmem hp),boxSum]
    simp_rw [pkEq]
    rw [show peak a p=f (p-1) by simp [f,← pkEq,Nat.sub_add_cancel hp],show u=(range (2*p-1)).erase (p-1) by rfl,
      sum_erase_eq_sub (mem_range.mpr (by omega))]
  rw [eq]
  have v : HasSum (fun i => if i ∈ u then f i else 0) (∑ i ∈ u,f i) := by
    simpa using (hasSum_sum_of_ne_finset_zero (s:=u) (L:=.unconditional ℕ)
      (f:=fun i => if i ∈ u then f i else 0) (by intro i hi;simp [hi]))
  have g := (peakN.summ (show 2≤a by linarith) hu).hasSum.sub v
  have s : Summable solo := powSum.mul_left _
  suffices e : ∀ i, 0 ≤ f i - (if i ∈ u then f i else 0) ∧
      f i - (if i ∈ u then f i else 0) ≤ sm a p * solo i by
    exact ⟨HasSum.nonneg (fun i => (e i).1) g,sub_nonneg.mp
      (HasSum.nonneg (fun i => sub_nonneg.mpr (e i).2) ((s.hasSum.mul_left (sm a p)).sub g))⟩
  intro i
  split
  · rw [sub_self];unfold solo power Coef.j sm;exact ⟨le_rfl,by positivity⟩
  next h =>
    simp only [u,mem_erase,mem_range] at h
    have b : (p:ℝ) ≤ max (Coef.j i) 1 := by
      rw [max_eq_left (j1 i),Coef.j];exact_mod_cast (by omega : p ≤ i+1)
    have v := envelope hp (j1 i) le_rfl ha hu b (peakN.bp i).le
      (by rw [max_eq_left (j1 i),peakB]; exact div_le_div_of_nonneg_right (by linarith [gu i]) (sq_nonneg _))
    rw [mul_one] at v
    rw [sub_zero,show f i = peakB i ^ a by simp [f,one]]
    exact ⟨Real.rpow_nonneg (peakN.bp _).le _,v⟩
lemma agree {s : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ s,f i=g i) (a : ℝ) :
    Q a f s = Q a g s := by
  apply sum_congr rfl
  intro i hi
  rw [h i hi,row,row]
  exact congrArg _ (sum_congr rfl fun j hj => by rw [h j hj])
lemma coreWeight (hp : p.Prime) (hi : i ∈ core p) (a : ℝ) : B p 1 a i = c a i := by
  simpa using mainWeight hp (by decide : 0<1) hi a
lemma peakQ (hp : p.Prime) (a : ℝ) :
    Y p 1 a = Q a (c a) (core p) + 2*∑ i ∈ core p,peak a i := by
  have pp := hp.pos
  rw [qeq,mul_one,splitPeak (pmem pp),← show core p = (box p).erase p from rfl,agree (fun i hi => coreWeight hp hi a),
    show B p 1 a p = (p:ℝ)^a by simpa using pk pp (by decide : 0<1) a,row,mul_sum]
  congr 2
  apply sum_congr rfl
  intro i hi
  have cop := hp.coprime_iff_not_dvd.mpr (coreDiv hi)
  rw [coreWeight hp hi,w,ite_eq_right (Ne.symm (mem_erase.mp hi).1),kernel,cop.gcd_eq_one,peak,
      Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  simp only [Nat.cast_one,one_pow,Real.one_rpow,div_eq_mul_inv,mul_inv_rev]
  have u : 0<(p:ℝ)^a := by positivity
  field_simp
  <;> ring
variable {C : ℝ}
def cutK (C : ℝ) := cap + 2*(C+cap1)
theorem cutLoss (h : Reg a C p q) (ha : 5/2≤a) :
    0 ≤ X a-Y p 1 a ∧ X a-Y p 1 a ≤ cutK C * sm a p := by
  have hp := h.hp.pos
  have x := cutQ hp ha h.hi
  rw [splitPeak (pmem hp),primeC h.hp h.odd] at x
  have u := cutSolo hp ha h.hi
  have y : 0 ≤ row a (c a) (core p) p :=
    sum_nonneg fun i _ => mul_nonneg (wn _ _ _) (cn _ _)
  have r : row a (c a) (core p) p ≤ C := by
    apply le_trans _ ((coreLe h.ap p).trans h.s)
    exact sum_le_sum fun i hi => mul_le_of_le_one_left (cn _ _)
      (w1 (by linarith) hp (mem_Ico.mp (mem_erase.mp hi).2).1)
  have z : 0 ≤ sm a p := by unfold sm;positivity
  rw [X,peakQ h.hp,cutK]
  unfold core sm at *
  constructor <;> linarith only [x.1,x.2,u.1,u.2,mul_nonneg z y,mul_le_mul_of_nonneg_left r z]
#print axioms cutLoss
end Pairing.Work
