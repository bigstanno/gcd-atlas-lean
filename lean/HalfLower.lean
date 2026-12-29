import HalfMass
import HalfNum
open Atlas Arrival Filter Set Study03
open scoped Topology
noncomputable section
namespace Halves
set_option maxHeartbeats 3200000

lemma low (i : ℕ) (c : ℝ) (h : c^2 * ((i:ℝ)+1)^3 ≤ 1) : c ≤ powN i s := by
  change c ≤ size i ^ (-s)
  rw [ Real.rpow_neg (sizePos i).le, ← one_div,le_div_iff₀ (Real.rpow_pos_of_pos (sizePos i) _)]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,← Real.rpow_mul_natCast (sizePos i).le,show s*(↑(2:ℕ))=↑(3:ℕ) by norm_num [s],Real.rpow_natCast,one_pow]
  exact h
def pt (i : ℕ) : P := ⟨(i,0), by simp [prim]⟩
lemma edgeLower (m : ℕ) (hm : 255 ≤ m) : 1/2 ≤ edges s m / (m:ℝ) := by
  have h := grouped s m
  rw [← h.tsum_eq]
  refine le_trans ?_ (h.summable.sum_le_tsum {pt 1,pt 2,pt 3} ?_)
  · have aux (i : ℕ) (a : 0 < i) (b : i≤3) (c : ℝ) (cp : 0≤c)
        (l : c^2*((i:ℝ)+1)^3≤1) :
        2*(c/size i)*(98/100) ≤ piece s m (pt i) := by
      have r : (255:ℝ) ≤ m := by exact_mod_cast hm
      have u : (i:ℝ)≤3 := by exact_mod_cast b
      have v : (m:ℝ) < size i * (((m/(i+1):ℕ):ℝ)+1) := by
        rw [← castSize];exact_mod_cast Nat.lt_mul_div_succ m (Nat.succ_pos i)
      have sh : 98/100 ≤ share m i := by
        rw [share,le_div_iff₀ (by positivity)]
        unfold size at *
        linarith
      simp only [piece,pt,tri,a,ite_true,show powN 0 s=1 by simp [powN],one_mul]
      rw [Real.rpow_sub (by positivity : (0:ℝ) < i+1),Real.rpow_one]
      have z := sizePos i
      exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (low i c l) z.le)
        (by norm_num)) sh (by norm_num) (by positivity)
    rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    have a := aux 1 (by decide) (by decide) (35/100) (by norm_num) (by norm_num)
    have b := aux 2 (by decide) (by decide) (19/100) (by norm_num) (by norm_num)
    have c := aux 3 (by decide) (by decide) (12/100) (by norm_num) (by norm_num)
    norm_num [size] at a b c
    linarith
  · intro p _
    unfold piece
    refine mul_nonneg ?_ (shareBound _ _).1
    unfold tri powN
    split <;> positivity

lemma baseLower (q : ℕ) (hq : 127 ≤ q) : 51/10 ≤ sumTo (base s) q := by
  have sub : ({0,1,3,5}:Finset ℕ) ⊆ Finset.range (M q) := by
    intro i hi
    simp at hi
    rw [Finset.mem_range];unfold M;omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=base s) sub ?_)
  · norm_num [base,par,weight3,show powN 0 s=1 by simp [powN]]
    linarith [low 1 (35/100) (by norm_num), low 3 (12/100) (by norm_num),low 5 (6/100) (by norm_num)]
  · intro i _ _
    unfold base par weight powN
    split <;> positivity
lemma diagBound (q : ℕ) :
    sumTo (diag s) q ≤ (sumTo (base s) q)^2 := by
  let B := base s
  have nn (i : ℕ) : 0 ≤ B i := by unfold B base par weight powN; split <;> positivity
  change (∑ i ∈ Finset.range (M q), B i ^ 2) ≤ (∑ i ∈ Finset.range (M q), B i)^2
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=B) (fun j _ => nn j) hi) (nn i)


lemma normalizedCross {q : ℕ} (hp : Nat.Prime (q+1)) (hq : 127 ≤ q) :
    55 ≤ cross (M q) (scaled s q) / (2*(q:ℝ)) := by
  rw [crossIdentity s hp (by omega)]
  have qr : (127:ℝ) ≤ q := by exact_mod_cast hq
  have z : 11*((q:ℝ)+1) ≤ size q ^ s := by
    rw [powS _ (sizePos q).le]
    unfold size
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.le_sqrt_of_sq_le (by linarith)
  have b : powN q s ≤ 1/10 := by
    by_contra! bad
    nlinarith only [cancel s q,qr,mul_le_mul z bad.le (by norm_num) (by linarith)]
  have a : 11*(q:ℝ) ≤ size q ^ s - powN q s := by linarith
  have t : 5 ≤ sumTo (base s) q - powN q s := by linarith [baseLower q hq]
  rw [le_div_iff₀ (by positivity : 0 < 2*(q:ℝ))]
  nlinarith [diagBound q, mul_le_mul a t (by norm_num) (by linarith)]

theorem large_twice_prime {q : ℕ} (hp : Nat.Prime (q+1)) (hq : 127 ≤ q) :
    Q s q < E s q := by
  have p : 0 < Arrival.norm s q := by unfold Arrival.norm;exact pow_pos (Real.rpow_pos_of_pos (sizePos _) _) _
  apply (mul_lt_mul_iff_right₀ p).mp
  apply (numerator_lt hp).trans
  rw [normE]
  have l := edgeLower (M q) (by unfold M;omega)
  exact lt_of_lt_of_le (by norm_num : (27:ℝ) < 1/2*55)
    (mul_le_mul l (normalizedCross hp hq) (by norm_num) (by linarith))
#print axioms large_twice_prime
end Halves
