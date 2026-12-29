import Finite
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace Arrival
def share (m i : ℕ) : ℝ := ((m/(i+1):ℕ):ℝ)*size i/m
lemma shareBound (m i : ℕ) : 0 ≤ share m i ∧ share m i ≤ 1 := by
  have p := sizePos i
  constructor
  · unfold share; positivity
  by_cases h : m=0
  · simp [share,h]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<m)).2
  rw [one_mul,← castSize]
  exact_mod_cast Nat.div_mul_le_self m (i+1)
lemma shareLim (i : ℕ) : Tendsto (fun m => share m i) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := size i)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun m : ℕ => 1 - size i / m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds _
    (Eventually.of_forall fun m => (shareBound m i).2)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp : (0:ℝ) < m := by positivity
  have le : (m:ℝ) < size i * (((m/(i+1):ℕ):ℝ)+1) := by
    rw [← castSize]
    exact_mod_cast Nat.lt_mul_div_succ m (Nat.succ_pos i)
  unfold share
  field_simp
  nlinarith

def piece (s : ℝ) (m : ℕ) (p : P) := 2*tri s p.val * share m p.val.1

lemma grouped (s : ℝ) (m : ℕ) : HasSum (piece s m) (edges s m / m) := by
  let F : Pair → ℝ := fun p => if p.2 < p.1 then kernel s p.1 p.2 else 0
  have h := splitPair.hasSum_iff.mpr (((finiteBox F m).mul_left 2).div_const (m:ℝ))
  apply h.prod_fiberwise
  intro p
  let c := if p.val.2 < p.val.1 then 2*(powN p.val.1 s * powN p.val.2 s)/(m:ℝ) else 0
  have t : HasSum (fun d : ℕ => if d < m/(p.val.1+1) then c else 0) (piece s m p) := by
    have a := hasSum_sum_of_ne_finset_zero (s := Finset.range (m/(p.val.1+1)))
      (f := fun d => if d < m/(p.val.1+1) then c else 0)
      (L := .unconditional ℕ) (by intro i hi; simp [show ¬i < m/(p.val.1+1) by simpa using hi])
    convert a using 1
    rw [Finset.sum_ite_of_true (by intro i hi; exact Finset.mem_range.mp hi),Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    unfold piece tri c
    split
    · have hp := sizePos p.val.1
      rw [show ((p.val.1:ℝ)+1)^(-s-1) = powN p.val.1 s / size p.val.1 by
        unfold powN size; rw [Real.rpow_sub (by positivity : (0:ℝ)<p.val.1+1),Real.rpow_one]]
      unfold share
      field_simp
    · ring
  apply t.congr_fun
  intro d
  change 2 * (if window m (scale d p.val) then F (scale d p.val) else 0) / (m:ℝ) = _
  have cmp : dil d p.val.2 < dil d p.val.1 ↔ p.val.2 < p.val.1 := by
    rw [← Nat.add_lt_add_iff_right (k := 1),dil_succ,dil_succ]; simp
  have fits : dil d p.val.1 < m ↔ d < m/(p.val.1+1) := by
    change dil d p.val.1 + 1 ≤ m ↔ d+1 ≤ _
    rw [dil_succ,Nat.le_div_iff_mul_le (by omega)]
  simp only [window,F,scale,cmp,edgeDil,c]
  split_ifs <;> first | ring1 | omega

lemma edgeLimit {s : ℝ} (hs : s ∈ strip) :
    Tendsto (fun m : ℕ => edges s m / m) atTop (𝓝 (mass s)) := by
  apply sandwich (massSeries hs) (grouped s)
  · intro m p
    have nn : 0 ≤ 2 * tri s p.val := by unfold tri powN; split <;> positivity
    exact ⟨mul_nonneg nn (shareBound _ _).1,mul_le_of_le_one_right nn (shareBound _ _).2⟩
  intro p
  simpa [piece] using (shareLim p.val.1).const_mul (2*tri s p.val)
end Arrival
