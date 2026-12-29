import FourBounds
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

def box (n : ℕ) := Ico 1 (2*n)
def core (n : ℕ) := (box n).erase n
def c (a : ℝ) (i : ℕ) := (((Nat.gcd 2 i:ℝ)^2)/(i:ℝ))^a
def B (p q : ℕ) (a : ℝ) (i : ℕ) := ((2:ℝ)*p)^a * kernel a i (2*(p*q))
def U (p q : ℕ) := (box p).image (q*·)
def V (p q : ℕ) := (core q).image (p*·)
def R (p q : ℕ) := (box (p*q) \ U p q) \ V p q
lemma cn (a : ℝ) (i : ℕ) : 0≤c a i := by unfold c;positivity
lemma bn (p q : ℕ) (a : ℝ) (i : ℕ) : 0≤B p q a i := by unfold B kernel;positivity
lemma boxSum (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ box n,f i = ∑ i ∈ range (2*n-1), f (i+1) := by
  symm
  apply sum_bij' (fun i _ => i+1) (fun i _ => i-1)
  all_goals simp [box] <;> omega
lemma cv (a : ℝ) (i : ℕ) : c a (i+1) = one i * colB i^a := by
  simp [c,one,colB,g,Coef.j]
lemma boxes (a : ℝ) (p : ℕ) : ∑ i ∈ box p, c a i = S a - trunc p a (S a) := by
  rw [boxSum,trunc];simp [c]
lemma cBound (ha : 1<a) (p : ℕ) : ∑ i ∈ box p,c a i ≤ S a := by
  rw [boxSum];simp_rw [cv]
  exact (colSummable ha).sum_le_tsum _ (fun i _ => mul_nonneg (colN.cp i) (Real.rpow_nonneg (colN.bp i).le _))
lemma pmem (hp : 0<p) : p ∈ box p := by simp [box];omega
lemma primeC (hp : p.Prime) (h : 2<p) (a : ℝ) : c a p = 1/(p:ℝ)^a := by
  have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) h)).symm
  rw [c,cop.gcd_eq_one,Real.div_rpow (by positivity) (by positivity)]
  simp
lemma coreSum (hp : p.Prime) (h : 2<p) (a : ℝ) :
    ∑ i ∈ core p,c a i = S a-trunc p a (S a)-1/(p:ℝ)^a := by
  rw [← boxes,← primeC hp h,core,sum_erase_eq_sub (pmem hp.pos)]
lemma coreDiv (hi : i ∈ core p) : ¬p ∣ i := by
  simp only [core,mem_erase,box,mem_Ico] at hi
  rintro ⟨k,rfl⟩
  rcases k with _|_|k
  · simp at hi
  · simp at hi
  have := Nat.mul_le_mul_left p (show 2≤k+1+1 by omega)
  rw [mul_comm p 2] at this
  omega
lemma mainWeight (hp : p.Prime) (hq : 0<q) (hi : i ∈ core p) (a : ℝ) : B p q a (q*i) = c a i := by
  have gc : Nat.gcd i (2*p) = Nat.gcd 2 i := by
    rw [Nat.Coprime.gcd_mul_right_cancel_right 2 (hp.coprime_iff_not_dvd.mpr (coreDiv hi)),Nat.gcd_comm]
  rw [B,kernel,show 2*(p*q)=q*(2*p) by ring,Nat.gcd_mul_left,gc,c]
  push_cast
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  have := hp.pos
  congr 1
  field_simp
  <;> ring
lemma pk (hp : 0<p) (hq : 0<q) (a : ℝ) : B p q a (p*q) = (p:ℝ)^a := by
  rw [B,kernel,Nat.gcd_eq_left (dvd_mul_left _ _)]
  push_cast
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
lemma swapB (hp : 0<p) (hq : 0<q) (a : ℝ) (i : ℕ) : B p q a i = ((p:ℝ)/q)^a*B q p a i := by
  rw [B,B,mul_comm q p,← mul_assoc (((p:ℝ)/q)^a),← Real.mul_rpow (by positivity) (by positivity),
    show (p:ℝ)/q*(2*q)=2*p by field_simp]

lemma inU (hq : 0<q) : i ∈ U p q ↔ i ∈ box (p*q) ∧ q ∣ i := by
  simp only [U,mem_image,box,mem_Ico]
  constructor
  · rintro ⟨x,⟨l,h⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hq l,(Nat.mul_lt_mul_of_pos_left h hq).trans_eq (by ring)⟩,dvd_mul_right _ _⟩
  rintro ⟨⟨h,k⟩,x,rfl⟩
  refine ⟨x,⟨Nat.pos_of_ne_zero (by rintro rfl;simp at h),?_⟩,rfl⟩
  rw [show 2*(p*q)=q*(2*p) by ring] at k
  exact Nat.lt_of_mul_lt_mul_left k
lemma inV (hp : 0<p) (hq : q.Prime) (h : p<q) :
    i ∈ V p q ↔ i ∈ box (p*q) ∧ ¬ q ∣ i ∧ p ∣ i := by
  constructor
  · intro e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp e
    have t : p*x ∈ U q p := mem_image.mpr ⟨x,(mem_erase.mp hx).2,rfl⟩
    rw [inU hp,mul_comm q p] at t
    exact ⟨t.1,fun u => coreDiv hx ((hq.dvd_mul.mp u).resolve_left (Nat.not_dvd_of_pos_of_lt hp h)),t.2⟩
  rintro ⟨e,nv,v⟩
  rw [mul_comm p q] at e
  have z := (inU hp).mpr ⟨e,v⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp z
  exact mem_image.mpr ⟨x,mem_erase.mpr ⟨by rintro rfl;exact nv (dvd_mul_left _ _),hx⟩,rfl⟩
def other (p q : ℕ) := box (p*q) \ U p q
lemma vsub (hp : 0<p) (hq : q.Prime) (h : p<q) : V p q ⊆ other p q := by
  intro x hx
  obtain ⟨f,n,_⟩ := (inV hp hq h).mp hx
  exact mem_sdiff.mpr ⟨f,fun g => n ((inU hq.pos).mp g).2⟩
lemma lowWeight (hp : p.Prime) (hq : q.Prime) (h : p<q) (hi : i ∈ R p q) (a : ℝ) :
    B p q a i = (1/(q:ℝ)^a)*c a i := by
  obtain ⟨g,w⟩ := mem_sdiff.mp hi
  obtain ⟨f,o⟩ := mem_sdiff.mp g
  have nq : ¬q ∣ i := fun k => o ((inU hq.pos).mpr ⟨f,k⟩)
  have np : ¬p ∣ i := fun k => w ((inV hp.pos hq h).mpr ⟨f,nq,k⟩)
  have eq := Nat.Coprime.gcd_mul_right_cancel_right 2
    ((hp.coprime_iff_not_dvd.mpr np).mul_left (hq.coprime_iff_not_dvd.mpr nq))
  rw [B,kernel,eq,Nat.gcd_comm,c,← Real.mul_rpow (by positivity) (by positivity),← Real.one_rpow a,
    ← Real.div_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  have := hp.pos
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
  <;> ring
lemma uSum (hp : p.Prime) (hq : 0<q) (a : ℝ) :
    ∑ i ∈ U p q,B p q a i = (∑ i ∈ core p,c a i)+(p:ℝ)^a := by
  rw [U,sum_image (fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hq e),← sum_erase_add _ _ (pmem hp.pos),
    mul_comm q p,pk hp.pos hq]
  exact congrArg (· + (p:ℝ)^a) (sum_congr rfl fun i hi => mainWeight hp hq hi a)
lemma vSum (hp : 0<p) (hq : q.Prime) (a : ℝ) :
    ∑ i ∈ V p q,B p q a i = ((p:ℝ)/q)^a * ∑ i ∈ core q,c a i := by
  rw [V,sum_image (fun i _ j _ e => Nat.eq_of_mul_eq_mul_left hp e),mul_sum]
  exact sum_congr rfl fun i hi => by rw [swapB hp hq.pos,mainWeight hq hp hi]
lemma rBound (hp : p.Prime) (hq : q.Prime) (h : p<q) (ha : 1<a) :
    ∑ i ∈ R p q,B p q a i ≤ 1/(q:ℝ)^a * S a := by
  calc
    _ = 1/(q:ℝ)^a * ∑ i ∈ R p q,c a i := by
      rw [mul_sum];exact sum_congr rfl fun i hi => lowWeight hp hq h hi _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (fun i hi => (mem_sdiff.mp (mem_sdiff.mp hi).1).1) (fun i _ _ => cn a i)).trans
        (cBound ha (p*q))) (by positivity)
lemma restId (hp : p.Prime) (h : 2<p) (hq : 0<q) (a : ℝ) :
    remain p q a (S a) = ∑ i ∈ other p q,B p q a i := by
  have u : U p q ⊆ box (p*q) := fun i hi => ((inU hq).mp hi).1
  have b : (∑ i,b p q a i) = ∑ i ∈ box (p*q),B p q a i := by
    rw [boxSum,← Fin.sum_univ_eq_sum_range];rfl
  rw [remain,mass,b,← sum_sdiff u,uSum hp hq,coreSum hp h,other]
  ring
#print axioms restId
end Pairing.Work
