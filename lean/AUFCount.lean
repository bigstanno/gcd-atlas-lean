import ATUpper
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n i j q : ℕ} {a : ℝ}

/-- Both the copy and every mixed pair. At least one of the old labels
is a multiple of q. As elsewhere, labels are indexed from zero. -/
def aufPairs (q : ℕ) :=
  (acPairs (6*q-1)).filter (fun k => q ∣ k.1.val+1 ∨ q ∣ k.2.val+1)

def aufRetained (q : ℕ) (a : ℝ) :=
  ∑ k ∈ aufPairs q, aeW a k * aeV a k

theorem aufCount (hq : 0 < q) : (aufPairs q).card ≤ 10*(6*q) := by
  let m := 6*q-1
  let S := (univ : Finset (Fin m)).filter (fun i => q ∣ i.val+1)
  have c : S.card = 5 := by
    refine Eq.trans ?_ (atLabels q hq)
    apply card_bij (fun i _ => i.val)
    · exact fun i hi => mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => Fin.ext h
    · intro j hj
      exact ⟨⟨j,mem_range.mp (mem_filter.mp hj).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
  have sub : aufPairs q ⊆ (S ×ˢ univ) ∪ (univ ×ˢ S) := by
    intro k hk
    rcases (mem_filter.mp hk).2 with h|h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [card_product,card_product,c,card_univ,Fintype.card_fin]
  omega

theorem aufKernel (ha : 0 ≤ a) (hi : i < n) (hj : j < n) :
    (n:ℝ)^(-(2*a)) ≤ Arrival.kernel a i j ∧ Arrival.kernel a i j ≤ 1 := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have w : 1 / (n:ℝ)^2 ≤ Arrival.kernel 1 i j := by
    have g : (1:ℝ) ≤ Nat.gcd (i+1) (j+1) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left _ (Nat.succ_pos i)
    have s : Arrival.size i * Arrival.size j ≤ (n:ℝ)^2 := by
      rw [← Arrival.castSize,← Arrival.castSize,sq]
      exact_mod_cast Nat.mul_le_mul (show i+1 ≤ n by omega) (show j+1 ≤ n by omega)
    rw [Study03.kernelValue]
    rw [div_le_div_iff₀ (by positivity) (mul_pos (Arrival.sizePos i) (Arrival.sizePos j)),
      one_mul]
    exact s.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ g))
  have b : Arrival.kernel 1 i j ≤ 1 := by
    rw [Study03.kernelValue,div_le_one (mul_pos (Arrival.sizePos i) (Arrival.sizePos j)),
        ← Arrival.castSize,← Arrival.castSize,sq]
    exact_mod_cast Nat.mul_le_mul (Nat.gcd_le_left _ (Nat.succ_pos _))
      (Nat.gcd_le_right _ (Nat.succ_pos _))
  rw [Halves.power a]
  constructor
  · have s := Real.rpow_le_rpow (by positivity) w ha
    rw [one_div,Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul np.le,
      Nat.cast_ofNat,← Real.rpow_neg np.le] at s
    exact s
  · exact Real.rpow_le_one (Study03.kn _ _).le b ha

private theorem aufPoint (ha : 0 ≤ a) (i j : ℕ) (hi : i < n) (hj : j < n) :
    0 ≤ Arrival.kernel a i j ∧ Arrival.kernel a i j ≤ 1 :=
  ⟨(show 0 ≤ (n:ℝ)^(-(2*a)) by positivity).trans (aufKernel ha hi hj).1,
    (aufKernel ha hi hj).2⟩

theorem aufMass (hq : 0 < q) (ha : 0 ≤ a) :
    0 ≤ aufRetained q a ∧ aufRetained q a ≤ 10*(↑(6*q:ℕ):ℝ) := by
  have h (k : Fin (6*q-1) × Fin (6*q-1)) :
      0 ≤ aeW a k * aeV a k ∧ aeW a k * aeV a k ≤ 1 := by
    have x := aufPoint ha _ _ k.1.isLt k.2.isLt
    have l : 6*q-1 < 6*q := by omega
    have y := aufPoint ha k.1 (6*q-1) (k.1.isLt.trans l) l
    have z := aufPoint ha k.2 (6*q-1) (k.2.isLt.trans l) l
    exact ⟨mul_nonneg x.1 (mul_nonneg y.1 z.1),
      (mul_le_of_le_one_left (mul_nonneg y.1 z.1) x.2).trans
        ((mul_le_of_le_one_left z.1 y.2).trans z.2)⟩
  refine ⟨sum_nonneg fun k _ => (h k).1,?_⟩
  refine (sum_le_sum (s:=aufPairs q) (fun k _ => (h k).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast aufCount hq

#print axioms aufCount
#print axioms aufKernel
#print axioms aufMass
end Pairing.Work.Growth
