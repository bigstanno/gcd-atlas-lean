import AKTransfer
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000
variable {p q : ℕ} {a : ℝ} {K : Finset ℕ}

/-- A common factor q and endpoint labels at most 2pq suffice for a
uniform lower bound on each of the three factors. -/
private theorem akOne (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    {i j d : ℕ} (hi : i+1 ≤ 2*(p*q)) (hj : j+1 ≤ 2*(p*q))
    (hd : 0 < d) (dvd : q ∣ d) :
    ((2*(p:ℝ))^(2*a))⁻¹ ≤
      (d:ℝ)^(2*a) / (Arrival.size i * Arrival.size j)^a := by
  have si : Arrival.size i ≤ 2*(p:ℝ)*q := by
    unfold Arrival.size
    rw [mul_assoc]
    exact_mod_cast hi
  have sj : Arrival.size j ≤ 2*(p:ℝ)*q := by
    unfold Arrival.size
    rw [mul_assoc]
    exact_mod_cast hj
  have sp := mul_pos (Arrival.sizePos i) (Arrival.sizePos j)
  have b : Arrival.size i * Arrival.size j ≤ (2*(p:ℝ)*q)^2 := by
    rw [sq]
    exact mul_le_mul si sj (Arrival.sizePos j).le (by positivity)
  have g : (q:ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd dvd
  calc
    _ = (q:ℝ)^(2*a) / ((2*(p:ℝ)*q)^2)^a := by
      rw [← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,
        Real.mul_rpow (by positivity : 0 ≤ 2*(p:ℝ)) (by positivity : 0 ≤ (q:ℝ))]
      field_simp
    _ ≤ _ := div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) g (by positivity))
      (by positivity) (Real.rpow_le_rpow sp.le b ha.le)

private theorem akLeg (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (i : Fin (2*(p*q)-1)) (u : q ∣ i.val+1) :
    ((2*(p:ℝ))^(2*a))⁻¹ ≤ Arrival.kernel a i (2*(p*q)-1) := by
  have eq : 2*(p*q)-1+1 = 2*(p*q) := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hi := i.isLt
  have sp := mul_pos (Arrival.sizePos i) (Arrival.sizePos (2*(p*q)-1))
  rw [Halves.power, Study03.kernelValue, Real.div_rpow (by positivity) sp.le,
      ← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat]
  apply akOne hp hq ha (by omega) eq.le (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
  exact Nat.dvd_gcd u (by rw [eq]; exact ⟨2*p,by ring⟩)

theorem akCliquePair (ks : K ⊆ Icc 1 (2*(p*q)-1)) (prime : q.Prime) (one : 1 ∈ K) (inc : q ∈ K)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (k : Fin (2*(p*q)-1) × Fin (2*(p*q)-1)) (u : q ∣ k.1.val+1) (v : q ∣ k.2.val+1) :
    ((2*(p:ℝ))^(6*a))⁻¹ ≤ akWeight K a k * aeV a k := by
  have ij : ((2*(p:ℝ))^(2*a))⁻¹ ≤ akWeight K a k :=
    le_trans (akOne hp hq ha (i:=k.1.val) (j:=k.2.val) (by have := k.1.isLt; omega)
      (by have := k.2.isLt; omega) hq (dvd_refl _)) (akCommon ha ks prime one inc k u v)
  let w := ((2*(p:ℝ))^(2*a))⁻¹
  have wp : 0 ≤ w := by unfold w; positivity
  have legs : w*w ≤ aeV a k :=
    mul_le_mul (akLeg hp hq ha k.1 u) (akLeg hp hq ha k.2 v) wp (wp.trans (akLeg hp hq ha k.1 u))
  refine le_trans (le_of_eq ?_) (mul_le_mul ij legs (mul_nonneg wp wp) (wp.trans ij))
  unfold w
  rw [← mul_inv, ← mul_inv, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
  rw [show 2*a+(2*a+2*a) = 6*a by ring]

private theorem akObsNonneg (n : ℕ) (ha : 0 < a) (ks : K ⊆ Icc 1 (n-1))
    (k : Fin (n-1) × Fin (n-1)) : 0 ≤ akWeight K a k * aeV a k := by
  have h (i : ℕ) : 0 < Arrival.kernel a i (n-1) := by
    rw [Halves.power]
    exact Real.rpow_pos_of_pos (Study03.kn _ _) _
  have t := akMono ha ks (empty_subset _) k
  simp only [akWeight,sum_empty] at t
  exact mul_nonneg t (mul_pos (h _) (h _)).le

/-- Any block containing 1 and q sees the entire family of q-multiples. -/
theorem akClique (ks : K ⊆ Icc 1 (2*(p*q)-1)) (prime : q.Prime) (one : 1 ∈ K) (inc : q ∈ K)
    (pg : 3 ≤ p) (le : p ≤ q) (ha : 0 < a) :
    let n := 2*(p*q)
    let s := acPairs (n-1)
    ((2*(p:ℝ)-1)*(2*(p:ℝ)-2))*(((2*(p:ℝ))^(6*a))⁻¹) ≤
      ∑ k ∈ s, akWeight K a k * aeV a k := by
  intro n s
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  let f (i : Fin (2*p-1)) : Fin (n-1) := ⟨afIndex q i, (afIndexLt hq).mpr i.isLt⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : afIndex q i = afIndex q j := congrArg Fin.val h
    exact Fin.ext ((afIndexDiv hq i).symm.trans ((congrArg (· / q) e).trans (afIndexDiv hq j)))
  have dv (i : Fin (2*p-1)) : q ∣ (f i).val+1 := by
    change q ∣ afIndex q i+1
    rw [afIndexEq hq]
    exact dvd_mul_left _ _
  let F (k : Fin (2*p-1) × Fin (2*p-1)) := (f k.1, f k.2)
  have injF : Function.Injective F := fun _ _ h =>
    Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  have sub : (acPairs (2*p-1)).image F ⊆ s := by
    intro k h
    obtain ⟨ij,hij,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,inj.ne (mem_filter.mp hij).2⟩
  calc
    _ = ∑ _k ∈ acPairs (2*p-1), ((2*(p:ℝ))^(6*a))⁻¹ := by
      rw [sum_const,nsmul_eq_mul,aeCard,Nat.cast_sub (by omega : 1 ≤ 2*p)]
      push_cast
      ring
    _ ≤ _ := sum_le_sum_of_injOn F injF.injOn sub
      (fun k _ => akCliquePair ks prime one inc hp hq ha (F k) (dv _) (dv _))
      (fun k _ _ => akObsNonneg n ha ks k)

#print axioms akCliquePair
#print axioms akClique
end Pairing.Work.Growth
