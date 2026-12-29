import AVSLaw
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem scaleNull (hq : q.Prime) (pg : 3 ≤ p) (a : ℝ) :
    ((↑(2*(p*q):ℕ):ℝ)-1) * (atNull (2*(p*q)) a * (↑((2*p)^2:ℕ):ℝ)^a) =
      auU p q a * auV p q a * (p:ℝ)^a := by
  let n := 2*(p*q)
  have hn : 4 ≤ n := by
    unfold n
    have := Nat.le_mul_of_pos_right p hq.pos
    omega
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have t : (n:ℝ)-2 ≠ 0 := by linarith
  have o : (n:ℝ)-1 ≠ 0 := by linarith
  have pow : ((↑((2*p)^2:ℕ)):ℝ)^a = (2:ℝ)^a * (↑(2*p:ℕ):ℝ)^a * (p:ℝ)^a := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    push_cast
    ring
  unfold auU auV
  rw [pow,atNull,aeAvg,aeCard,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,
    show (n:ℝ)-1-1 = (n:ℝ)-2 by ring]
  dsimp only [n] at o t ⊢
  field_simp


/-- A sufficiently large score at one test exponent beats the crude
escape bound by using the normalizations at that exponent itself. -/
theorem avsScoreAt (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (far : 3*p ≤ q)
    (sz : 5000000 ≤ 2*(p*q)) (ha : 2 ≤ a)
    (small : 576*(p:ℝ)^2*((2:ℝ)/3)^a ≤ 1) (test : (p:ℝ)^a ≤ 7*p*q) :
    1 < nScore a (2*(p*q)) := by
  let n := 2*(p*q)
  have nr : (5000000:ℝ) ≤ n := by exact_mod_cast sz
  have hn : 4 ≤ n := by unfold n; omega
  have pr : (3:ℝ) ≤ p := by exact_mod_cast pg
  have pp : 0 < (p:ℝ) := by linarith
  have h1 : 1 ≤ a := by linarith
  have tp : 0 < ((2:ℝ)/3)^a := by positivity
  have x := (auObserved hp hq pg (by omega) h1).1
  have t : 576*((2:ℝ)/3)^a ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 576 ≤ 576*(p:ℝ)^2) tp.le).trans small
  have r : 576*(p:ℝ)*((2:ℝ)/3)^a ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 576*(p:ℝ) ≤ 576*(p:ℝ)^2) tp.le).trans small
  have u : auU p q a ≤ 21/20 := by
    refine (auoSharp hn (even_two_mul _) ha).2.trans ?_
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2/3),
        Real.rpow_two, show ∀ b : ℝ, b/(((2:ℝ)/3)^2) = 9/4*b by intro b; ring]
    linarith only [t]
  have v : auV p q a ≤ 21/10 := by
    have z := (avsV hp hq pg far h1).2
    have w := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 ≤ 2/3) (by linarith : 0 ≤ a)
    rw [avsSquare] at z
    linarith only [z,w,t,mul_le_mul_of_nonneg_right r tp.le]
  have vp := (auIncoming hp hq pg (by omega) h1).1
  have up : auU p q a * auV p q a * (p:ℝ)^a ≤ 21/20 * (21/10) * (7*p*q) :=
    mul_le_mul (mul_le_mul u v (by linarith) (by norm_num)) test (by positivity) (by norm_num)
  have low : ((n:ℝ)-1)*8 ≤ ((n:ℝ)-1) * auS p q a :=
    mul_le_mul_of_nonneg_left x (by linarith)
  have price : 21/20 * (21/10) * (7*(p:ℝ)*q) < ((n:ℝ)-1)*8 := by
    unfold n at nr ⊢
    push_cast at nr ⊢
    linarith only [nr]
  have z := up.trans_lt (price.trans_le low)
  rw [← scaleNull hq pg] at z
  have cmp : atNull n a < atObs n a :=
    lt_of_mul_lt_mul_right
      (lt_of_mul_lt_mul_left z (show 0 ≤ (n:ℝ)-1 by linarith))
      (show 0 ≤ (↑((2*p)^2:ℕ):ℝ)^a by positivity)
  rw [aeScoreIff _ hn]
  have sp : 0 < ((acPairs (n-1)).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (aeNE (show 2 ≤ n-1 by omega))
  simp only [aeCov,sub_pos,aeAvg]
  rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right sp]
  exact cmp

#print axioms avsScoreAt
end Pairing.Work.Growth
