import AHGroup
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000
variable {n m p q : ℕ} {a : ℝ}

theorem ahHighKernelPos (a : ℝ) (i j : ℕ) : 0 < Arrival.kernel a i j := by
  rw [Halves.power]
  exact Real.rpow_pos_of_pos (Study03.kn _ _) _

private theorem ahHighObsPos (n : ℕ) (a : ℝ) (k : Fin (n-1) × Fin (n-1)) :
    0 ≤ ahShared n a k * aeV a k := by
  have sp := mul_pos (Arrival.sizePos k.1) (Arrival.sizePos k.2)
  apply mul_nonneg
  · unfold ahShared
    positivity
  · exact (mul_pos (ahHighKernelPos a _ _) (ahHighKernelPos a _ _)).le

private theorem ahHighHit (ha : 0 < a) (i j : Fin (n-1)) (ne : i ≠ j)
    (dvd : Nat.gcd (i.val+1) (j.val+1) ∣ n) :
    (Study03.cell n (i.val,j.val))^a ≤
      ∑ k ∈ acPairs (n-1), ahShared n a k * aeV a k := by
  have mem : (i,j) ∈ acPairs (n-1) := mem_filter.mpr ⟨mem_univ _,ne⟩
  refine le_trans (le_of_eq ?_) (single_le_sum
    (f := fun k => ahShared n a k * aeV a k) (fun k _ => ahHighObsPos n a k) mem)
  rw [(ahSharedEq ha (i,j)).mpr dvd]
  have ne' : i.val ≠ j.val := fun e => ne (Fin.ext e)
  simp only [Study03.cell,ite_eq_right ne',Study03.V,aeW,aeV,Halves.power a]
  rw [Real.mul_rpow (mul_pos (Study03.kn _ _) (Study03.kn _ _)).le (Study03.kn _ _).le,
    Real.mul_rpow (Study03.kn _ _).le (Study03.kn _ _).le,mul_assoc]

/-- The pair of old labels q, 2q is retained by the shared-divisor sum. -/
theorem ahHighUnit (pg : 3 ≤ p) (qg : 0 < q) (ha : 0 < a) :
    let n := 2*(p*q)
    (Study03.unit3 p)^a ≤ ∑ k ∈ acPairs (n-1), ahShared n a k * aeV a k := by
  intro n
  have big := Nat.mul_le_mul_right q pg
  have qn : q ∣ n := ⟨2*p,by unfold n; ring⟩
  have tqn : 2*q ∣ n := ⟨p,by unfold n; ring⟩
  have t : Study03.unit3 p ≤ Study03.cell n (q-1,2*q-1) :=
    Study03.hit (a:=q) (b:=q) (c:=2*q) (by unfold n; omega) qg (by omega)
      (by omega) (by omega) dvd_rfl (dvd_mul_left _ _) dvd_rfl qn dvd_rfl tqn (by unfold n; ring)
  let i : Fin (n-1) := ⟨q-1,by unfold n; omega⟩
  let j : Fin (n-1) := ⟨2*q-1,by unfold n; omega⟩
  have ne : i ≠ j := by
    intro e
    have h : q-1 = 2*q-1 := congrArg Fin.val e
    omega
  have dvd : Nat.gcd (i.val+1) (j.val+1) ∣ n := by
    apply (Nat.gcd_dvd_left _ _).trans
    change q-1+1 ∣ n
    rwa [Nat.sub_add_cancel qg]
  exact (Real.rpow_le_rpow (by unfold Study03.unit3; positivity) t ha.le).trans
    (ahHighHit ha i j ne dvd)

theorem ahHighWitness (pg : 3 ≤ p) (qg : 0 < q) (ha : 0 < a) (ua : a ≤ 1/2) :
    let n := 2*(p*q)
    1 / (2*(p:ℝ)) ≤ ∑ k ∈ acPairs (n-1), ahShared n a k * aeV a k := by
  have pp : 0 < p := by omega
  have pr : (3:ℝ) ≤ p := by exact_mod_cast pg
  have u : Study03.unit3 p ≤ 1 := by
    unfold Study03.unit3
    exact div_le_one_of_le₀ (one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*p)) (by positivity)
  rw [← zHalfUnit pp]
  exact (Real.rpow_le_rpow_of_exponent_ge (by unfold Study03.unit3; positivity) u ua).trans
    (ahHighUnit pg qg ha)

#print axioms ahHighUnit
#print axioms ahHighWitness
end Pairing.Work.Growth
