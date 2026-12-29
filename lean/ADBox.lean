import ADHinge
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1400000
def adVal (a : ℕ × ℕ) : ℝ := (a.1:ℝ)*((a.2:ℝ)+1)
def adPay (x : ℝ) (i j : ℕ × ℕ) :=
  max (Real.log (x / (adVal i * adVal j))) 0

theorem adEmbed {m : ℕ} (x : ℝ) (U : Finset (ℕ × ℕ))
    (f : Fin m → ℕ × ℕ) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ U) (eq : ∀ i : Fin m, aaDen i m = (f i).1 * ((f i).2 + 1)) :
    Study03.total (m:=m) (fun i j =>
      max (Real.log (x / ((aaDen i m : ℝ) * aaDen j m))) 0) ≤
    ∑ i ∈ U, ∑ j ∈ U, if i=j then 0 else adPay x i j := by
  have g (i : Fin m) : (aaDen i m:ℝ) = adVal (f i) := by
    rw [eq i, adVal]; push_cast; rfl
  have h (i j : ℕ × ℕ) : 0 ≤ if i=j then 0 else adPay x i j := by
    split
    · exact le_rfl
    · exact le_max_right _ _
  have sub : univ.image f ⊆ U := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem i
  unfold Study03.total
  refine sum_le_sum_of_injOn f inj.injOn sub ?_
    (fun i _ _ => sum_nonneg fun j _ => h i j)
  intro i _
  refine sum_le_sum_of_injOn f inj.injOn sub ?_ (fun j _ _ => h _ j)
  intro j _
  simp only [Study03.off, inj.eq_iff, adPay, g, le_refl]

theorem adSeparate (x : ℝ) (s : Finset (ℕ × ℕ)) (a : ℕ × ℕ) (ha : a ∉ s) :
    (∑ i ∈ insert a s, ∑ j ∈ insert a s, if i=j then 0 else adPay x i j) ≤
      2 * (∑ j ∈ s, adPay x a j) + ∑ i ∈ s, ∑ j ∈ s, adPay x i j := by
  rw [sum_insert ha,sum_insert ha,ite_eq_left rfl, zero_add, two_mul,add_assoc]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    split
    · exact le_max_right _ _
    · exact le_rfl
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [sum_insert ha,ite_eq_right (show i ≠ a by rintro rfl; exact ha hi)]
    apply add_le_add
    · unfold adPay
      rw [mul_comm (adVal i)]
    · apply sum_le_sum
      intro j _
      split
      · exact le_max_right _ _
      · exact le_rfl

theorem adAnchor {x : ℝ} (hx : 0 < x) (m : ℕ) (s : Finset ℕ)
    (pos : ∀ c ∈ s, 0 < c) :
    2 * (∑ j ∈ s ×ˢ range m, adPay x (2,0) j) ≤ x * ∑ c ∈ s, (c:ℝ)⁻¹ := by
  rw [sum_product, mul_sum,mul_sum]
  apply sum_le_sum
  intro c hc
  have cp := pos c hc
  have aux := adSingle m (x:=x/(2*(c:ℝ))) (by positivity)
  calc
    _ = 2 * ∑ i ∈ range m, max (Real.log (x/(2*(c:ℝ)) / ((i:ℝ)+1))) 0 := by
      refine congrArg (2 * ·) (sum_congr rfl (fun i _ => ?_))
      simp only [adPay, adVal, Nat.cast_ofNat, Nat.cast_zero, zero_add, mul_one,
        div_eq_mul_inv, mul_inv]
      ring_nf
    _ ≤ 2*(x/(2*(c:ℝ))) := by linarith
    _ = x * (c:ℝ)⁻¹ := by ring
theorem adBulk {x : ℝ} (hx : 0 < x) (m : ℕ) (s : Finset ℕ)
    (pos : ∀ c ∈ s, 0 < c)
    (lim : ∀ c ∈ s, ∀ d ∈ s, x ≤ 8 * ((c:ℝ)*d)) :
    (∑ i ∈ s ×ˢ range m, ∑ j ∈ s ×ˢ range m, adPay x i j) ≤
      3*x * (∑ c ∈ s, (c:ℝ)⁻¹)^2 := by
  rw [sum_product, sq, ← mul_assoc, mul_sum]
  refine sum_le_sum ?_
  intro d hd
  simp_rw [sum_product]
  rw [sum_comm, mul_sum, sum_mul]
  refine sum_le_sum ?_
  intro c hc
  have pc := pos c hc
  have pd := pos d hd
  have ha : 0 < x / ((d:ℝ)*c) := by positivity
  have hb : x / ((d:ℝ)*c) ≤ 8 := (div_le_iff₀ (by positivity)).mpr (lim d hd c hc)
  calc
    _ = ∑ i ∈ range m, ∑ j ∈ range m,
          max (Real.log (x / ((d:ℝ)*c) / (((i:ℝ)+1)*((j:ℝ)+1)))) 0 := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [adPay, adVal, div_eq_mul_inv, mul_inv]
        ring_nf
    _ ≤ 3 * (x / ((d:ℝ)*c)) := adDouble m ha hb
    _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring

#print axioms adBulk
#print axioms adEmbed
#print axioms adSeparate
#print axioms adAnchor
end Pairing.Work.Growth
