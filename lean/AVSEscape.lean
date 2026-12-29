import AVSOld
import AVSSign
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem balance' (hq : q.Prime) (pg : 3 ≤ p)
    (tie : nScore a (2*(p*q)) = 1) :
    ((↑(2*(p*q):ℕ):ℝ)-1) * auS p q a = auU p q a * auV p q a * (p:ℝ)^a := by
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
  unfold auS auU auV
  rw [pow,auTie hn tie,atNull,aeAvg,aeCard,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,
    show (n:ℝ)-1-1 = (n:ℝ)-2 by ring]
  dsimp only [n] at o t ⊢
  field_simp

theorem avsEscapeAt (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (lt : p < q)
    (ha : 1 ≤ a) (tie : nScore a (2*(p*q)) = 1) : (q:ℝ) ≤ 2048 * (p:ℝ)^a := by
  let n := 2*(p*q)
  have hn : 6 ≤ n := by
    unfold n
    have := Nat.le_mul_of_pos_right p hq.pos
    omega
  have h6 : (6:ℝ) ≤ n := by exact_mod_cast hn
  have pr : (3:ℝ) ≤ p := by exact_mod_cast pg
  have pp : 0 < (p:ℝ) := by linarith
  have ap : 0 ≤ a := by linarith
  have x := (auObserved hp hq pg lt.le ha).1
  have y : auU p q a ≤ 20 := by
    have b := (abs_le.mp (avsOld hn (even_two_mul _) ha)).2
    change auU p q a - _ ≤ _ at b
    have j : (8:ℝ)/n ≤ 2 := (div_le_iff₀ (by linarith : (0:ℝ)<n)).mpr (by linarith)
    have r := Real.rpow_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) ap
    have s := Real.rpow_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ap
    have t := Real.rpow_le_one (by norm_num : (0:ℝ) ≤ 4/9) (by norm_num) ap
    linarith only [j,b,r,s,t]
  obtain ⟨v,z⟩ := auIncoming hp hq pg lt ha
  have z' : auV p q a ≤ 514 * (p:ℝ) := by
    have zz : (↑(2*p:ℕ):ℝ)/((↑(2*p:ℕ):ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have w := mul_le_mul_of_nonneg_left (Real.rpow_le_one (by positivity) zz
      (sub_nonneg.mpr ha)) (show 0 ≤ 256 * (↑(2*p:ℕ):ℝ) by positivity)
    unfold auErr at z
    push_cast at w z
    linarith only [pr,w,z]
  have up := mul_le_mul_of_nonneg_right
    (mul_le_mul y z' (by linarith : 0 ≤ auV p q a) (by norm_num))
    (show 0 ≤ (p:ℝ)^a by positivity)
  have lo := mul_le_mul_of_nonneg_left x (show 0 ≤ (n:ℝ)-1 by linarith)
  rw [←balance' hq pg tie] at up
  unfold n at lo h6
  push_cast at lo up h6
  apply le_of_mul_le_mul_left _ pp
  linarith only [lo,up,h6,show 0 ≤ (p:ℝ)*(p:ℝ)^a by positivity]

theorem avsEscape (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (lt : p < q)
    (sz : 5000000 ≤ 2*(p*q)) {B : ℝ} (large : 2048 * (p:ℝ)^B < q) :
    ∃ v : ℝ, B < v ∧ 0 < v ∧ nScore v (2*(p*q)) = 1 ∧
        (∀ t : ℝ, 0 < t → nScore t (2*(p*q)) = 1 → t = v) := by
  obtain ⟨v,hv,tie,before,after,_⟩ := atShape hp hq pg lt.le sz
  refine ⟨v,?_,by linarith,tie,?_⟩
  · have e := avsEscapeAt hp hq pg lt (by linarith : 1 ≤ v) tie
    by_contra! h
    have t := Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (p:ℝ) by exact_mod_cast hp.one_lt.le) h
    linarith only [e,t,large]
  · intro t ht he
    exact le_antisymm (le_of_not_gt fun gt => (after t gt).ne he)
      (le_of_not_gt fun l => (before t ht l).ne' he)

#print axioms avsEscapeAt
#print axioms avsEscape
end Pairing.Work.Growth
