import Actual
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

variable {k : ℕ}
def reduce (n i : ℕ) := (n/Nat.gcd n i-1,i/Nat.gcd n i-1)
lemma partsRed (hn : 0<n) (hi : 0 < i) :
    ((reduce n i).1+1)*Nat.gcd n i=n ∧ ((reduce n i).2+1)*Nat.gcd n i=i := by
  have t := Nat.gcd_pos_of_pos_left i hn
  simp only [reduce,Nat.sub_add_cancel (Nat.div_pos (Nat.gcd_le_left i hn) t),
    Nat.sub_add_cancel (Nat.div_pos (Nat.gcd_le_right n hi) t),Nat.div_mul_cancel (Nat.gcd_dvd_left n i),
    Nat.div_mul_cancel (Nat.gcd_dvd_right n i),and_self]
lemma injRed (hn : 0<n) (hi : 0 < i) (hj : 0 < j) (e : reduce n i=reduce n j) : i=j := by
  obtain ⟨x,y⟩ := partsRed hn hi
  obtain ⟨u,v⟩ := partsRed hn hj
  rw [e] at x y
  have f := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (x.trans u.symm)
  rw [f] at y
  exact y.symm.trans v
lemma redKernel (hn : 0<n) (hi : 0 < i) (a : ℝ) :
    kernel a n i = pair (reduce n i)^(-a) := by
  obtain ⟨x,y⟩ := partsRed hn hi
  have u := Nat.gcd_pos_of_pos_left i hn
  have v : pair (reduce n i)*(Nat.gcd n i:ℝ)^2=(n:ℝ)*i := by
    unfold pair Coef.j
    rw [pow_two,mul_mul_mul_comm,← Nat.cast_add_one,← Nat.cast_add_one,
      ← Nat.cast_mul,← Nat.cast_mul,x,y]
  rw [kernel,← v,Real.rpow_neg (by linarith [pair1 (reduce n i)])]
  have r : 0<pair (reduce n i) := by linarith [pair1 (reduce n i)]
  rw [← Real.inv_rpow r.le]
  congr 1
  field_simp
def rowCap := ∑' z,pair z ^ (-(2:ℝ))
lemma capPos : 0<rowCap := by
  apply (show 0<pair (0,0)^(-(2:ℝ)) by unfold pair Coef.j;positivity).trans_le
  exact sm2.le_tsum _ (fun z _ => Real.rpow_nonneg (by linarith [pair1 z]) _)
lemma rowBound (hn : 0<n) (ha : 2≤a) (m : ℕ) :
    (∑ i : Fin m,kernel a n (i.val+1)) ≤ rowCap := by
  let f := fun i : Fin m => reduce n (i.val+1)
  have inj : Set.InjOn f ↑(univ : Finset (Fin m)) := by
    intro i _ j _ h
    exact Fin.ext (Nat.succ.inj (injRed hn (Nat.succ_pos _) (Nat.succ_pos _) h))
  apply le_trans _ (sm2.sum_le_tsum (univ.image f) (fun z _ => Real.rpow_nonneg (by linarith [pair1 z]) _))
  rw [sum_image inj]
  exact sum_le_sum fun i _ => by
    rw [redKernel hn (Nat.succ_pos _)]
    exact Real.rpow_le_rpow_of_exponent_le (pair1 _) (by linarith)

def net (n : ℕ) (a : ℝ) (i j : Fin (n-1)) := kernel a (i.val+1) (j.val+1)
def leg (n : ℕ) (a : ℝ) (i : Fin (n-1)) := kernel a n (i.val+1)
def arms (n : ℕ) (a : ℝ) (i j : Fin (n-1)) := leg n a i * leg n a j
def gain (n : ℕ) (a : ℝ) := score (net n a) (arms n a)
lemma netBound (ha : 2≤a) (n : ℕ) : total (net n a) ≤ ((n-1:ℕ):ℝ)*rowCap := by
  rw [show ((n-1:ℕ):ℝ)*rowCap = ∑ _ : Fin (n-1),rowCap by simp]
  apply sum_le_sum
  intro i _
  apply le_trans _ (rowBound (Nat.succ_pos i.val) ha (n-1))
  apply sum_le_sum
  intro j _
  unfold Board.off net kernel
  split <;> first | exact le_rfl | positivity
lemma armBound (ha : 2≤a) (hn : 0<n) : total (arms n a) ≤ rowCap^2 := by
  have e : (∑ i,leg n a i)^2 ≤ rowCap^2 := pow_le_pow_left₀ (sum_nonneg fun i _ => by unfold kernel;positivity) (rowBound hn ha _) 2
  apply le_trans _ e
  rw [pow_two,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold Board.off arms leg kernel
  split <;> first | exact le_rfl | positivity
#print axioms rowBound
end Pairing.Work
