import Glue03
import Range03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

lemma fitsGood {n a b : ℕ} (hn : 145 ≤ n) (hb : 0 < b) (hs : (b:ℝ)*massV n ≤ a) (h : fits n a b) : Good n := by
  unfold fits at h
  have r := (Nat.cast_lt (α:=ℝ)).mpr h
  push_cast [Nat.cast_sub (show 2≤n by omega)] at r
  have sqb := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (mass_nn _)) hs 2
  unfold Good
  apply (mul_lt_mul_iff_left₀ (show 0 < (b:ℝ)^2 by positivity)).mp
  nlinarith only [r,mul_le_mul_of_nonneg_left sqb (sq_nonneg (ell n:ℝ))]
lemma cheapGood {n : ℕ} (hn : 145≤n) (small : n<1000000) (hc : cheap n) : Good n := by
  let a := topProd (part n)
  let b := botProd (part n)
  have hb : 0 < b := prodPositive _
  have bp : (0:ℝ)<b := by exact_mod_cast hb
  have up : 0<part n := by have := partB hn;omega
  have s := sigmaBound up
  rw [evalProd] at s
  change sigma (part n) ≤ (a:ℝ)/b at s
  have one := sigmaOne up
  have le : b ≤ a := by
    exact_mod_cast (show (b:ℝ) ≤ a by linarith [(le_div_iff₀ bp).mp s,mul_le_mul_of_nonneg_left one bp.le])
  have m := mul_le_mul_of_nonneg_right (logSmall (by omega : 0<n) small) (sub_nonneg.mpr one)
  have z : logB n*(sigma (part n)-1) ≤ 15*((a:ℝ)/b-1) := by linarith
  change (if special n then fits n (b+45*(a-b)) (2*b) else fits n (15*(a-b)) b) at hc
  by_cases sp : special n
  · rw [ite_eq_left sp] at hc
    have e : 2*part n=n := by simp [part,sp];unfold special at sp;omega
    have odd : part n%2=1 := by simp [part,sp];unfold special at sp;omega
    have d := massDouble up odd
    rw [e] at d
    apply fitsGood hn (by positivity) _ hc
    push_cast [Nat.cast_sub le]
    have w : massV n ≤ 1/2+45/2*((a:ℝ)/b-1) := by linarith
    field_simp at w
    linarith
  · rw [ite_eq_right sp] at hc
    have e : part n=n := ite_eq_right sp
    rw [e] at z
    have w := (massBase (by omega : 1≤n)).trans z
    apply fitsGood hn hb _ hc
    push_cast [Nat.cast_sub le]
    field_simp at w
    linarith
lemma midGood {n : ℕ} (hn : 145 ≤ n) (small : n<1000000) (nr : ¬rev n) : Good n := by
  by_cases c : cheap n
  · exact cheapGood hn small c
  have h : fits n (units n) B := by simpa [ok,c,nr,show ¬n≤144 by omega] using mid_ok small
  apply fitsGood hn (by decide) _ h
  unfold massV
  rw [Finset.mul_sum]
  exact (sumB (n-1) (fun i => kernelB i (n-1))).2
#print axioms midGood
end Study03
