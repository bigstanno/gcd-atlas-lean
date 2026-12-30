import AYTwoSums
import AYSmall

noncomputable section
namespace Pairing.Work.Growth.Dichotomy.Two
open Finset Real Board
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {n : ℕ}

attribute [local irreducible] nScore
variable {a b : ℝ}

theorem observed (h : IsPersistent n) (hb : 0 < b)
    (hit : ∃ k ∈ acPairs (n-1), aeV 1 k = b)
    (align : ∀ k ∈ acPairs (n-1), aeV 1 k = b → (aeW 1 k = 1/2 ↔ IsPersistent n))
    (a : ℝ) :
    2 ≤ ∑ k ∈ acPairs (n-1), (aeW 1 k / (1/2:ℝ))^a * (aeV 1 k / b)^a := by
  obtain ⟨⟨i,j⟩,hm,eq⟩ := hit
  have ne : i ≠ j := (mem_filter.mp hm).2
  have diff : (i,j) ≠ (j,i) := fun e => ne (congrArg Prod.fst e)
  have rev : (j,i) ∈ acPairs (n-1) := mem_filter.mpr ⟨mem_univ _,ne.symm⟩
  have eq' : aeV 1 (j,i) = b := by
    rw [← eq]
    unfold aeV
    exact mul_comm _ _
  have sub : ({(i,j),(j,i)} : Finset _) ⊆ acPairs (n-1) := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact hm
    · rwa [mem_singleton.mp hk]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f := fun k => (aeW 1 k / (1/2:ℝ))^a * (aeV 1 k / b)^a) sub (fun k _ _ =>
    (mul_pos (rpow_pos_of_pos (div_pos (Study03.kn _ _) (by norm_num)) a)
      (rpow_pos_of_pos (div_pos (mul_pos (Study03.kn _ _) (Study03.kn _ _)) hb) a)).le))
  rw [sum_pair diff,(align _ hm eq).mpr h,(align _ rev eq').mpr h,eq,eq',div_self hb.ne']
  norm_num

theorem incoming (hn : 4 ≤ n) (h : IsPersistent n) (ha : 2 ≤ a) (hb : 0 < b)
    (maxV : ∀ k ∈ acPairs (n-1), aeV 1 k ≤ b) :
    (∑ k ∈ acPairs (n-1), (aeV 1 k / b)^a) ≤ 2*mass n+(mass n)^2/4 := by
  obtain ⟨tp,tl,tc⟩ := firstFacts hn
  let t : Fin (n-1) := ⟨first n-1,by omega⟩
  have tid : t.val+1 = first n := Nat.sub_add_cancel tp
  let p : ℝ := n.minFac
  let f (i : Fin (n-1)) := Arrival.kernel 1 i.val (n-1)
  let Y (i : Fin (n-1)) := weight n.minFac (cost n (i.val+1))
  have fp (i) : 0 < f i := Study03.kn _ _
  have pp : 0 < p := by unfold p; exact_mod_cast Nat.minFac_pos n
  have top : f t * p = 1 := by
    have z := costId hn t
    rw [tid,tc] at z
    exact z
  obtain ⟨j,ne,cheap⟩ := twoCheap hn h t
  have sec : 1 ≤ f j * (2*p) := by
    have c : (cost n (j.val+1):ℝ) ≤ 2*p := by unfold p; exact_mod_cast cheap
    exact (costId hn j).symm.le.trans (mul_le_mul_of_nonneg_left c (fp j).le)
  have bp : 1 ≤ b*(2*p^2) := by
    have e : f t * f j ≤ b := maxV (t,j) (mem_filter.mpr ⟨mem_univ _,ne⟩)
    calc
      1 ≤ (f t*p)*(f j*(2*p)) := by rw [top,one_mul]; exact sec
      _ = f t*f j*(2*p^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e (by positivity)
  have Yeq (i) : Y i = (2*p*f i)^2 := by
    have w : f i = ((cost n (i.val+1)):ℝ)⁻¹ := eq_inv_of_mul_eq_one_left (costId hn i)
    unfold Y weight
    rw [w,div_eq_mul_inv]
  have topY : Y t = 4 := by
    rw [Yeq, show 2*p*f t = 2 by linarith [top]]
    norm_num
  let B (k : Fin (n-1) × Fin (n-1)) := Y k.1 * Y k.2
  have bound (k) (hk : k ∈ acPairs (n-1)) : (aeV 1 k / b)^a ≤ B k/4 := by
    have vp : 0 < aeV 1 k := mul_pos (fp _) (fp _)
    have le := rpow_le_rpow_of_exponent_ge (div_pos vp hb)
      ((div_le_one hb).mpr (maxV k hk)) ha
    rw [rpow_two] at le
    have vs : aeV 1 k / b ≤ aeV 1 k * (2*p^2) := by
      rw [div_le_iff₀ hb]
      nlinarith only [mul_le_mul_of_nonneg_left bp vp.le]
    apply le.trans
    apply (pow_le_pow_left₀ (div_pos vp hb).le vs 2).trans
    unfold B
    rw [Yeq,Yeq]
    change (f k.1*f k.2*(2*p^2))^2 ≤ _
    exact le_of_eq (by ring)
  have big : (∑ k ∈ acPairs (n-1), B k) + 16 ≤ (mass n + 4)^2 := by
    have out : (t,t) ∉ acPairs (n-1) := fun ht => (mem_filter.mp ht).2 rfl
    have cnt : B (t,t) = 16 := by change Y t * Y t = _; rw [topY]; norm_num
    rw [add_comm,← cnt,← sum_insert out]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => by
      unfold B Y weight; positivity))
    have ysum : mass n + 4 = ∑ i, Y i := mass_eq hn
    rw [ysum,sq,sum_mul, Fintype.sum_prod_type]
    exact le_of_eq (sum_congr rfl fun i _ => (mul_sum univ Y (Y i)).symm)
  apply (sum_le_sum bound).trans
  rw [← sum_div]
  nlinarith

/-- A fixed, size-independent endpoint for every persistent arrival. -/
theorem persistentTwo (hn : 4 ≤ n) (h : IsPersistent n) (ha : 2 ≤ a) :
    1 < nScore a n := by
  by_cases small : n ≤ 13
  · exact through13 hn small h (by linarith)
  obtain ⟨b,bp,maxV,hit,align⟩ := aligned hn (runner hn)
  have m : (3:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ n-1 by omega)
  have s := massTest (show 14 ≤ n by omega) h
  have ok : 8 * mass n + (mass n)^2 < 2*(((n-1:ℕ):ℝ)-1) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  have ew : (∑ k ∈ acPairs (n-1), (aeW 1 k/(1/2:ℝ))^a) ≤ 4*((n-1:ℕ):ℝ) := by
    convert PrimeLarge.upperU (show 0<n-1 by omega) (show 1≤a by linarith) using 1
    exact sum_congr rfl (fun k _ => by unfold PrimeLarge.U; congr 1; ring)
  rw [← Tail.normalized hn b bp a]
  refine control m (observed h bp hit align a) ew (incoming hn h ha bp maxV) ?_ ?_ ok
  · exact sum_pos (fun k _ => rpow_pos_of_pos (div_pos (Study03.kn _ _) (by norm_num)) a)
      (aeNE (by omega))
  · exact sum_pos (fun k _ => rpow_pos_of_pos (div_pos
      (mul_pos (Study03.kn _ _) (Study03.kn _ _)) bp) a) (aeNE (by omega))

#print axioms persistentTwo
end Pairing.Work.Growth.Dichotomy.Two
