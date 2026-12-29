import ARHarm
import AHTransfer

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 850000
variable {n d p q : ℕ}

/-- Sum on the unshifted labels, including every integer in [1,M]. -/
def aubSum (n M : ℕ) (s : ℝ) := ∑ i ∈ Icc 1 M, ((Nat.gcd i n : ℝ)/(i:ℝ))^s

/-- Dividing each label by its gcd with n embeds one fibre into 1,...,M.
The target index for arH is shifted down by one. -/
private theorem aubFibre (hd : d ∈ n.divisors) (M : ℕ) (s : ℝ) :
    ∑ i ∈ (Icc 1 M).filter (fun i => Nat.gcd i n = d), ((Nat.gcd i n : ℝ)/(i:ℝ))^s
      ≤ arH M s := by
  let S := (Icc 1 M).filter (fun i => Nat.gcd i n = d)
  let f (i : ℕ) := i/d-1
  have dp := Nat.pos_of_mem_divisors hd
  have iden (i : ℕ) (hi : i ∈ S) : i = d*(f i+1) := by
    obtain ⟨h,g⟩ := mem_filter.mp hi
    have dv : d ∣ i := g ▸ Nat.gcd_dvd_left i n
    have le := Nat.le_of_dvd (mem_Icc.mp h).1 dv
    have up := (Nat.le_div_iff_mul_le dp).mpr (by simpa using le : 1*d ≤ i)
    unfold f
    rw [Nat.sub_add_cancel up,Nat.mul_div_cancel' dv]
  have inj : Set.InjOn f S := by
    intro i hi j hj eq
    rw [iden i hi,iden j hj,eq]
  have sub : S.image f ⊆ range M := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have le : f i+1 ≤ i := (Nat.le_mul_of_pos_left _ dp).trans_eq (iden i hi).symm
    exact mem_range.mpr (le.trans (mem_Icc.mp (mem_filter.mp hi).1).2)
  unfold arH
  refine sum_le_sum_of_injOn (g:=ahPower 1 s) f inj sub ?_ (fun j _ _ => by unfold ahPower; positivity)
  intro i hi
  have g := (mem_filter.mp hi).2
  have eq : (i:ℝ) = (d:ℝ)*((f i:ℝ)+1) := by exact_mod_cast iden i hi
  have scalar : (d:ℝ)/i = 1/((f i:ℝ)+1) := by
    rw [eq]
    field_simp
  rw [g,ahPower,Nat.cast_one,scalar]

theorem aubBound (hp : p.Prime) (hq : q.Prime) (M : ℕ) (s : ℝ) :
    aubSum (2*(p*q)) M s ≤ 8 * arH M s := by
  let n := 2*(p*q)
  have np : n ≠ 0 := by unfold n; have := hp.pos; have := hq.pos; positivity
  have h (i : ℕ) (_ : i ∈ Icc 1 M) : Nat.gcd i n ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,np⟩
  have nn : 0 ≤ arH M s := sum_nonneg fun _ _ => by unfold ahPower; positivity
  unfold aubSum
  rw [← sum_fiberwise_of_maps_to h (fun i => ((Nat.gcd i n : ℝ)/(i:ℝ))^s)]
  refine (sum_le_sum (fun d hd => aubFibre hd M s)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ahCount hp hq) nn

theorem aubLow (hp : p.Prime) (hq : q.Prime) (M : ℕ) :
    aubSum (2*(p*q)) M (2/3) ≤ 24*(M:ℝ)^(1/3:ℝ) := by
  refine (aubBound hp hq M (2/3)).trans ?_
  rcases M with _|m
  · simp [arH]
  have h := arHUpper (K:=1) (m:=m+1) (by decide) (by omega)
    (show (0:ℝ) < 2/3 by norm_num) (by norm_num)
  have one : arH 1 (2/3) = 1 := by simp [arH,ahPower]
  rw [one,Nat.cast_one,Real.one_rpow,show (1:ℝ)-2/3=1/3 by norm_num] at h
  linarith only [h]

#print axioms aubBound
#print axioms aubLow
end Pairing.Work.Growth
