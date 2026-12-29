import ATStrict
import ZAnchor
import ZLegHalf
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3500000
variable {m p q : ℕ} {a : ℝ}

/-- Identify exactly the part of the full sum from the q-copy. -/
theorem auhCopy (hp : 0 < p) (hq : 0 < q) (a : ℝ) :
    let m := 2*(p*q)-1
    atObs (2*p) a = ∑ k ∈ (acPairs m).filter (fun k => q ∣ k.1.val+1 ∧ q ∣ k.2.val+1),
      aeW a k * aeV a k := by
  intro m
  let n := 2*(p*q)
  let f (i : Fin (2*p-1)) : Fin (n-1) := ⟨afIndex q i, (afIndexLt hq).mpr i.isLt⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : afIndex q i = afIndex q j := congrArg Fin.val h
    exact Fin.ext ((afIndexDiv hq i).symm.trans ((congrArg (· / q) e).trans (afIndexDiv hq j)))
  let F (k : Fin (2*p-1) × Fin (2*p-1)) := (f k.1, f k.2)
  have injF : Function.Injective F := fun _ _ h =>
    Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  have sub : (acPairs (2*p-1)).image F ⊆ acPairs (n-1) := by
    intro k h
    obtain ⟨ij,hij,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,inj.ne (mem_filter.mp hij).2⟩
  have idx : afIndex q (2*p-1) = n-1 := by
    have t := afIndexEq hq (2*p-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*p),Nat.mul_assoc] at t
    unfold n
    omega
  have leg (i : Fin (2*p-1)) : Arrival.kernel a (f i) (n-1) = Arrival.kernel a i (2*p-1) :=
    by simpa only [idx] using atDilate hq a i (2*p-1)
  have pre (i : Fin m) (hit : q ∣ i.val+1) : ∃ j, f j = i := by
    obtain ⟨r,e⟩ := hit
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at e)
    have eq : afIndex q (r-1) = i.val := by
      apply Nat.succ.inj
      change afIndex q (r-1) + 1 = i.val + 1
      rw [afIndexEq hq,Nat.sub_add_cancel hr,mul_comm,e]
    have lo : afIndex q (r-1) < 2*(p*q)-1 := by rw [eq]; exact i.isLt
    exact ⟨⟨r-1,(afIndexLt hq).mp lo⟩,Fin.ext eq⟩
  have eq : (acPairs m).filter (fun k => q ∣ k.1.val+1 ∧ q ∣ k.2.val+1) =
      (acPairs (2*p-1)).image F := by
    apply Subset.antisymm
    · intro k h
      obtain ⟨hk,hi,hj⟩ := mem_filter.mp h
      obtain ⟨i,ei⟩ := pre k.1 hi
      obtain ⟨j,ej⟩ := pre k.2 hj
      have ne : i ≠ j := by
        rintro rfl
        exact (mem_filter.mp hk).2 (ei.symm.trans ej)
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩,Prod.ext ei ej⟩
    · intro k h
      refine mem_filter.mpr ⟨sub h,?_⟩
      obtain ⟨ij,_,rfl⟩ := mem_image.mp h
      change q ∣ afIndex q ij.1+1 ∧ q ∣ afIndex q ij.2+1
      simp only [afIndexEq hq,dvd_mul_left,and_self]
  rw [eq,sum_image injF.injOn]
  unfold atObs
  refine sum_congr rfl fun k _ => ?_
  change _ = Arrival.kernel a (f k.1) (f k.2) *
    (Arrival.kernel a (f k.1) (n-1) * Arrival.kernel a (f k.2) (n-1))
  rw [leg,leg,show Arrival.kernel a (f k.1) (f k.2) = Arrival.kernel a k.1 k.2 from
    atDilate hq a _ _]
  rfl


/-- At the reference exponent the entire observed population costs at most 256. -/
theorem auhHalf (hp : p.Prime) (hq : q.Prime) : atObs (2*(p*q)) (1/2) ≤ 256 := by
  let m := 2*(p*q)-1
  let v (i : Fin m) := Arrival.kernel (1/2) i m
  have pos (i : Fin m) : 0 ≤ v i := by
    rw [show v i = (Arrival.kernel 1 i m)^(1/2:ℝ) from Halves.power _ i m]
    exact Real.rpow_nonneg (Study03.kn _ _).le _
  have cap (i j : Fin m) : Arrival.kernel (1/2) i j ≤ 1 := by
    rw [Halves.power]
    refine Real.rpow_le_one (Study03.kn _ _).le ?_ (by norm_num)
    rw [Study03.kernelValue,div_le_one (mul_pos (Arrival.sizePos i) (Arrival.sizePos j)),
      ← Arrival.castSize,← Arrival.castSize,sq]
    exact_mod_cast Nat.mul_le_mul (Nat.gcd_le_left _ (Nat.succ_pos _))
      (Nat.gcd_le_right _ (Nat.succ_pos _))
  calc
    _ ≤ ∑ k ∈ acPairs m, v k.1 * v k.2 :=
      sum_le_sum fun k _ => mul_le_of_le_one_left (mul_nonneg (pos k.1) (pos k.2)) (cap _ _)
    _ = Study03.total (fun i j => v i * v j) := aeSum (fun i j => v i * v j)
    _ ≤ 16^2 := zIncomingSq v pos (zLegHalf hp hq)
    _ = 256 := by norm_num

#print axioms auhCopy
#print axioms auhHalf
end Pairing.Work.Growth
