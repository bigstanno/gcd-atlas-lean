import AVSGap
import AVSOldCount
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

theorem avsTriple (hn : 6 ≤ n) (ev : Even n) (a : ℝ) :
    1 + 1/2 * ((2:ℝ)/3)^a ≤
      (∑ k ∈ acPairs (n-1), aeW a k) * (2:ℝ)^a / ((n:ℝ)-2) := by
  have nr : (6:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by linarith : (0:ℝ)< n-2),sum_mul]
  let m := n-1
  have sub : auoTop m ⊆ acPairs m := filter_subset _ _
  rw [← sum_sdiff sub,auoPrincipal (by omega) ev]
  have incl : avsClass m 3 ⊆ acPairs m \ auoTop m := by
    intro k h
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,
      disjoint_left.mp (avsDisjoint m (by decide : 2 ≤ 3) (by decide : 2 ≤ 2) (by decide)) h⟩
  have cmp : (∑ k ∈ avsClass m 3, (aeW 1 k * 2)^a) ≤
      ∑ k ∈ acPairs m \ auoTop m, aeW a k * (2:ℝ)^a := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg incl fun k _ _ =>
      Real.rpow_nonneg (mul_nonneg (Study03.kn _ _).le (by norm_num)) _) ?_
    refine sum_le_sum fun k _ => ?_
    rw [aeW,aeW,Halves.power a,Real.mul_rpow (Study03.kn _ _).le (by norm_num)]
  rw [avsLayer m (by decide : 2 ≤ 3)] at cmp
  norm_num only [Nat.cast_ofNat] at cmp
  have count : (n:ℝ) ≤ 4*↑(m/3)+2 := by
    exact_mod_cast (show n ≤ 4*(m/3)+2 by unfold m; omega)
  have c := mul_le_mul_of_nonneg_right count (show 0 ≤ ((2:ℝ)/3)^a by positivity)
  linarith only [cmp,c]

theorem avsSquare (a : ℝ) : ((4:ℝ)/9)^a = ((2:ℝ)/3)^a * ((2:ℝ)/3)^a := by
  rw [←Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

theorem avsSignAt (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (far : 3*p ≤ 2*q)
    (ha : 2 ≤ a) (tie : nScore a (2*(p*q)) = 1)
    (small : 576 * (p:ℝ)^2 * ((2:ℝ)/3)^a < 1) :
    a < Real.log (8*(p:ℝ)*q) / Real.log p := by
  have lt : p < q := by omega
  have n6 : 6 ≤ 2*(p*q) := by have := Nat.le_mul_of_pos_right p hq.pos; omega
  have u : 1 + 1/2 * ((2:ℝ)/3)^a ≤ auU p q a := avsTriple n6 (even_two_mul _) a
  have v := (auIncoming hp hq pg lt (by linarith : 1 ≤ a)).1
  obtain ⟨lo,h⟩ := avsX hp hq pg far (by linarith : 1 ≤ a)
  rw [avsSquare] at h
  have tp : 0 < ((2:ℝ)/3)^a := by positivity
  have u1 : 1 ≤ auU p q a := by linarith
  have su : auS p q a / 8 < auU p q a := by
    linarith only [mul_lt_mul_of_pos_right small tp,h,u]
  have vp : 0 < 4 * auU p q a * auV p q a :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have ratio : auRatio p q a < 1 := by
    rw [auRatio,div_mul_eq_mul_div,div_lt_one vp]
    have s0 : 0 < auS p q a := by linarith
    have x := mul_le_mul_of_nonneg_left v (show 0 ≤ auU p q a by linarith)
    have z : 0 ≤ auS p q a * (1 / (↑(2*(p*q):ℕ):ℝ)) := by positivity
    linarith only [su,z,x]
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have rp : 0 < auRatio p q a := by rw [auBalance hp hq pg lt ha tie]; positivity
  rw [← sub_neg,auCenter hp hq pg lt ha tie]
  exact div_neg_of_neg_of_pos (Real.log_neg rp ratio)
    (Real.log_pos (by exact_mod_cast hp.one_lt))

theorem avsSign (hp : p.Prime) (pg : 3 ≤ p) :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∃ v : ℝ, 0 < v ∧ nScore v (2*(p*q)) = 1 ∧
        (∀ t : ℝ, 0 < t → nScore t (2*(p*q)) = 1 → t = v) ∧
        v < Real.log (8*(p:ℝ)*q) / Real.log p := by
  have lim := (tendsto_rpow_atTop_of_base_lt_one ((2:ℝ)/3) (by norm_num)
    (by norm_num)).const_mul (576*(p:ℝ)^2)
  rw [mul_zero] at lim
  obtain ⟨B,hB⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  obtain ⟨R,hR⟩ := atEscape hp pg (max B 2)
  refine ⟨max (3*p) R,fun q hq hq' => ?_⟩
  obtain ⟨v,hv,_,tie,before,after⟩ := hR q hq (by omega)
  have v2 := (le_max_right B 2).trans hv.le
  refine ⟨v,by linarith,tie,?_,avsSignAt hp hq pg (by omega) v2 tie
    (hB v ((le_max_left B 2).trans hv.le))⟩
  intro t ht e
  rcases lt_trichotomy t v with b|b|b
  · exact False.elim ((before t ht b).ne e.symm)
  · exact b
  · exact False.elim ((after t b).ne e)

#print axioms avsTriple
#print axioms avsSquare
#print axioms avsSignAt
#print axioms avsSign
end Pairing.Work.Growth
