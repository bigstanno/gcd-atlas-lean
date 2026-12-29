import ASMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {n p q i j : ℕ} {a : ℝ}

theorem atDilate (hq : 0 < q) (a : ℝ) (i j : ℕ) :
    Arrival.kernel a (afIndex q i) (afIndex q j) = Arrival.kernel a i j := by
  rw [Halves.power a, Halves.power a, Study03.kernelValue, Study03.kernelValue]
  congr 1
  simp only [← Arrival.castSize, afIndexEq hq, Nat.gcd_mul_right, Nat.cast_mul]
  have qp : (0:ℝ) < q := by positivity
  field_simp

theorem atOrdinary (hq : q.Prime) (a : ℝ) (i : ℕ) (nd : ¬ q ∣ i+1) :
    Arrival.kernel a i (6*q-1) = Arrival.kernel a i 5 / (q:ℝ)^a := by
  have eq : 6*q-1+1=6*q := by have := hq.pos; omega
  have cp : Nat.Coprime (i+1) q := (hq.coprime_iff_not_dvd.mpr nd).symm
  have g : Nat.gcd (i+1) (6*q) = Nat.gcd (i+1) 6 := by
    rw [Nat.mul_comm, cp.symm.gcd_mul_left_cancel_right]
  rw [Halves.power a, Halves.power a, Study03.kernelValue, Study03.kernelValue,
    ← Arrival.castSize (6*q-1),eq,g,Nat.cast_mul,← Arrival.castSize 5]
  have hi := Arrival.sizePos i
  rw [← Real.div_rpow (by positivity) (by positivity)]
  norm_num [div_div, mul_assoc]

def atObs (n : ℕ) (a : ℝ) :=
  ∑ k ∈ acPairs (n-1), aeW a k * aeV a k

theorem atLabels (q : ℕ) (hq : 0 < q) :
    ((range (6*q-1)).filter (fun j => q ∣ j+1)).card = 5 := by
  have h := afReindex (p:=3) hq (fun _ => (1:ℝ))
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h
  rw [show 6*q=2*(3*q) by ring]
  exact_mod_cast h.symm

/-- The q-multiples contain a copy of the entire smaller graph. -/
theorem atCopy (hq : 0 < q) (hp : 0 < p) (a : ℝ) :
    atObs (2*p) a ≤ atObs (2*(p*q)) a := by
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
  have pos (i j : ℕ) : 0 < Arrival.kernel a i j := by
    rw [Halves.power]
    exact Real.rpow_pos_of_pos (Study03.kn _ _) _
  unfold atObs
  refine sum_le_sum_of_injOn F injF.injOn sub ?_ (fun k _ _ =>
    (mul_pos (pos k.1 k.2) (mul_pos (pos k.1 (n-1)) (pos k.2 (n-1)))).le)
  intro k _
  change _ ≤ Arrival.kernel a (f k.1) (f k.2) *
    (Arrival.kernel a (f k.1) (n-1) * Arrival.kernel a (f k.2) (n-1))
  rw [leg,leg,show Arrival.kernel a (f k.1) (f k.2) = Arrival.kernel a k.1 k.2 from
    atDilate hq a _ _]
  exact le_rfl

#print axioms atDilate
#print axioms atOrdinary
#print axioms atLabels
#print axioms atCopy
end Pairing.Work.Growth
