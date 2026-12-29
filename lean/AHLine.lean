import AHHarm

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1300000

/-- The arithmetic factor contributed by one incident edge. -/
def ahB (n : ℕ) (a : ℝ) := ∑ e ∈ n.divisors, afJ a e / (e:ℝ)

def ahL (n d : ℕ) (a s : ℝ) (i : ℕ) :=
  if d ∣ i+1 then ahPower n s i * (Nat.gcd (i+1) n : ℝ)^(2*a) else 0

private def ahPoint (n c : ℕ) (s : ℝ) (i : ℕ) :=
  if c ∣ i+1 then ahPower n s i else 0

private theorem ahDivPos {e n : ℕ} (he : e ∈ n.divisors) : 0 < e :=
  Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2)

private theorem ahJUpper {e : ℕ} (he : 0 < e) {a : ℝ} (ha : 0 < a) :
    afJ a e ≤ (e:ℝ)^(2*a) := by
  rw [← afJSum ha he]
  exact single_le_sum (f := afJ a) (fun t ht => (afJPos ha (ahDivPos ht)).le)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,he.ne'⟩)

theorem ahBOne {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a) : 1 ≤ ahB n a := by
  have u : afJ a 1 = 1 := by simpa using afJSum ha (by decide : 0 < 1)
  have h : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  have bound := single_le_sum (f := fun e : ℕ => afJ a e / (e:ℝ))
    (fun e he => div_nonneg (afJPos ha (ahDivPos he)).le (Nat.cast_nonneg _)) h
  simpa [ahB,u] using bound

private theorem ahPointPos (n c : ℕ) (s : ℝ) (i : ℕ) : 0 ≤ ahPoint n c s i := by
  unfold ahPoint ahPower
  split <;> positivity

private theorem ahExpand {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a) (s : ℝ) (i : ℕ) :
    ahL n 1 a s i = ∑ e ∈ n.divisors, afJ a e * ahPoint n e s i := by
  have gp := Nat.gcd_pos_of_pos_left n (Nat.succ_pos i)
  have ds : (Nat.gcd (i+1) n).divisors = n.divisors.filter (fun e => e ∣ i+1) := by
    ext e
    rw [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter, Nat.mem_divisors]
    have np : n ≠ 0 := by omega
    simp only [gp.ne',np,ne_eq,not_false_eq_true,and_true]
    tauto
  rw [ahL, ite_eq_left (one_dvd _), ← afJSum ha gp, ds, mul_sum, sum_filter]
  simp only [ahPoint, mul_ite, mul_zero, mul_comm (ahPower n s i)]

theorem ahLHi {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a) (au : a < 1) :
    (1-a) * (∑ i ∈ range (n-1), ahL n 1 a a i) ≤ (n:ℝ)*ahB n a := by
  simp only [ahExpand hn ha]
  rw [sum_comm, ahB, mul_sum, mul_sum]
  refine sum_le_sum fun e he => ?_
  have ep := ahDivPos he
  have er : (0:ℝ) < e := by exact_mod_cast ep
  rw [← mul_sum]
  change (1-a) * (afJ a e * ahLine n e a) ≤ _
  calc
    _ = afJ a e / (e:ℝ) * ((e:ℝ)*(1-a)*ahLine n e a) := by field_simp
    _ ≤ afJ a e / (e:ℝ) * n :=
      mul_le_mul_of_nonneg_left (ahLineHi hn ep ha au) (div_nonneg (afJPos ha ep).le er.le)
    _ = _ := mul_comm _ _

private theorem ahDrop {n c : ℕ} (hc : 1 ≤ c) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    ahLine n c s - ((n:ℝ)/c)^s ≤
      ∑ i ∈ range (n-1), if i=j then (0:ℝ) else ahPoint n c s i := by
  have eq (i : ℕ) : (if i=j then (0:ℝ) else ahPoint n c s i) =
      ahPoint n c s i - (if i=j then ahPoint n c s j else 0) := by
    by_cases h : i=j <;> simp [h]
  simp only [eq, sum_sub_distrib, sum_ite_eq']
  change (∑ i ∈ range (n-1), ahPoint n c s i) - _ ≤ _
  apply sub_le_sub_left
  split
  · unfold ahPoint
    split
    next dv =>
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hc)
          (by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos j) dv)) hs.le
    · positivity
  · positivity

/-- Multiples of d*e form a subset of the multiples of lcm(d,e).
All weights are nonnegative, so restricting to this subset is safe. -/
private theorem ahRestrict {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a)
    (s : ℝ) (d i : ℕ) :
    (∑ e ∈ n.divisors, afJ a e * ahPoint n (d*e) s i) ≤ ahL n d a s i := by
  by_cases hd : d ∣ i+1
  · have eq : ahL n d a s i = ahL n 1 a s i := by simp [ahL,hd]
    rw [eq, ahExpand hn ha]
    refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (afJPos ha (ahDivPos he)).le
    by_cases hit : d*e ∣ i+1
    · have he' : e ∣ i+1 := dvd_trans (dvd_mul_left _ _) hit
      simp [ahPoint,hit,he']
    · rw [ahPoint, ite_eq_right hit]
      exact ahPointPos _ _ _ _
  · have no (e : ℕ) : ¬ d*e ∣ i+1 := fun h => hd (dvd_trans (dvd_mul_right _ _) h)
    simp [ahL,hd,ahPoint,no]

private theorem ahEachLo {n d e : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) (he : 1 ≤ e)
    {a : ℝ} (ha : 0 < a) (au : 2*a < 1) (j : ℕ) :
    (n:ℝ)*(afJ a e / (e:ℝ)) - 2*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) ≤
      (d:ℝ)*(1-2*a) * (afJ a e *
        (∑ i ∈ range (n-1), if i=j then (0:ℝ) else ahPoint n (d*e) (2*a) i)) := by
  have hp : 0 < 2*a := by positivity
  have er : (0:ℝ) < e := by exact_mod_cast he
  have dep : 0 < d*e := Nat.mul_pos hd he
  have lo := (ahLineLo hn dep hp au).trans
    (mul_le_mul_of_nonneg_left (ahDrop (n:=n) dep hp j)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr au.le)))
  have ratio : (afJ a e / (e:ℝ)) * (e:ℝ)^(1-2*a) ≤ 1 := by
    rw [Real.rpow_sub er, Real.rpow_one,
      show afJ a e / (e:ℝ) * ((e:ℝ)/(e:ℝ)^(2*a)) = afJ a e / (e:ℝ)^(2*a) by field_simp]
    exact (div_le_one (by positivity)).mpr (ahJUpper he ha)
  have loss : afJ a e / (e:ℝ) * (2*(n:ℝ)^(2*a)*(↑(d*e : ℕ):ℝ)^(1-2*a)) ≤
      2*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    exact (le_of_eq (by ring : _ = (2*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)) *
      (afJ a e / (e:ℝ) * (e:ℝ)^(1-2*a)))).trans
      (mul_le_of_le_one_right (by positivity) ratio)
  calc
    _ ≤ afJ a e / (e:ℝ) * ((n:ℝ) - 2*(n:ℝ)^(2*a)*(↑(d*e : ℕ):ℝ)^(1-2*a)) := by
      rw [mul_sub, mul_comm _ (n:ℝ)]
      exact sub_le_sub_left loss _
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left lo (div_nonneg (afJPos ha he).le er.le)).trans_eq ?_
      rw [Nat.cast_mul]
      field_simp

/-- The incident line after deleting an arbitrary label. The factor 16
accounts for at most eight possible divisors, each costing at most two. -/
theorem ahLLo {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) (card : n.divisors.card ≤ 8)
    {a : ℝ} (ha : 0 < a) (au : 2*a < 1) (j : ℕ) :
    (n:ℝ)*ahB n a - 16*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) ≤
      (d:ℝ)*(1-2*a) * (∑ i ∈ range (n-1), if i=j then (0:ℝ) else ahL n d a (2*a) i) := by
  have fee : (∑ _ ∈ n.divisors, 2*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)) ≤
      16*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a) := by
    rw [sum_const, nsmul_eq_mul]
    have h : (n.divisors.card:ℝ) ≤ 8 := by exact_mod_cast card
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ e ∈ n.divisors,
        ((n:ℝ)*(afJ a e / (e:ℝ)) - 2*(n:ℝ)^(2*a)*(d:ℝ)^(1-2*a)) := by
      rw [sum_sub_distrib, ahB, mul_sum]
      exact sub_le_sub_left fee _
    _ ≤ ∑ e ∈ n.divisors, (d:ℝ)*(1-2*a) * (afJ a e *
        (∑ i ∈ range (n-1), if i=j then (0:ℝ) else ahPoint n (d*e) (2*a) i)) :=
      sum_le_sum fun e he => ahEachLo hn hd (ahDivPos he) ha au j
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr au.le))
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      by_cases h : i = j
      · simp [h]
      · simpa [h] using ahRestrict hn ha (2*a) d i

#print axioms ahBOne
#print axioms ahLHi
#print axioms ahLLo
end Pairing.Work.Growth
