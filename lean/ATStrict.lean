import ATUpper
noncomputable section
namespace Pairing.Work.Growth
open Finset Board
set_option maxHeartbeats 3000000
variable {n p q i j : ℕ} {a : ℝ}
theorem atStrict (qg : 2 ≤ q) (hp : 3 ≤ p) (a : ℝ) :
    atObs (2*p) a < atObs (2*(p*q)) a := by
  let n := 2*(p*q)
  have hq : 0 < q := by omega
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
  have larger : 2*p-1 < n-1 := by
    have h := Nat.mul_le_mul_left p qg
    unfold n
    omega
  have card : ((acPairs (2*p-1)).image F).card < (acPairs (n-1)).card := by
    rw [card_image_of_injective _ injF]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [aeCard,aeCard]
    have l : (↑(2*p-1:ℕ):ℝ) < ↑(n-1:ℕ) := by exact_mod_cast larger
    have b : (2:ℝ) ≤ (↑(2*p-1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ 2*p-1 by omega)
    nlinarith only [l,b,mul_pos (sub_pos.mpr l) (show 0 < (↑(n-1:ℕ):ℝ) + ↑(2*p-1:ℕ) - 1 by linarith)]
  let w (k : Fin (n-1) × Fin (n-1)) := aeW a k * aeV a k
  have ss : (acPairs (2*p-1)).image F ⊂ acPairs (n-1) :=
    ⟨sub,fun h => card.not_ge (card_le_card h)⟩
  have t : 0 < ∑ k ∈ acPairs (n-1) \ (acPairs (2*p-1)).image F, w k :=
    sum_pos (fun k _ => mul_pos (pos k.1 k.2) (mul_pos (pos k.1 (n-1)) (pos k.2 (n-1))))
      (sdiff_nonempty.mpr ss.2)
  have lt : (∑ k ∈ (acPairs (2*p-1)).image F, w k) < ∑ k ∈ acPairs (n-1), w k := by
    rw [← sum_sdiff sub]
    exact lt_add_of_pos_left _ t
  refine lt_of_eq_of_lt ?_ lt
  rw [sum_image injF.injOn]
  refine sum_congr rfl fun k _ => ?_
  change _ = Arrival.kernel a (f k.1) (f k.2) *
    (Arrival.kernel a (f k.1) (n-1) * Arrival.kernel a (f k.2) (n-1))
  rw [leg,leg,show Arrival.kernel a (f k.1) (f k.2) = Arrival.kernel a k.1 k.2 from
    atDilate hq a _ _]
  rfl

def atGap (q : ℕ) (a : ℝ) := atObs 6 a - atNull (2*(3*q)) a

theorem atContinuous (q : ℕ) : Continuous (atGap q) := by
  have ke (i j : ℕ) : Continuous (fun a : ℝ => Arrival.kernel a i j) := by
    have e : (fun a : ℝ => Arrival.kernel a i j) =
        (fun a : ℝ => Real.exp (a * Real.log (Arrival.kernel 1 i j))) :=
      funext fun a => (aeKernelExp a i j).symm
    rw [e]
    fun_prop
  have left : Continuous (fun a : ℝ => atObs 6 a) :=
    continuous_finsetSum (acPairs 5) (fun k _ =>
      (ke k.1 k.2).mul ((ke k.1 5).mul (ke k.2 5)))
  let m := 2*(3*q)-1
  have old : Continuous (fun a : ℝ => ∑ k ∈ acPairs m, aeW a k) :=
    continuous_finsetSum (acPairs m) (fun k _ => ke k.1 k.2)
  have leg : Continuous (fun a : ℝ => ∑ k ∈ acPairs m, aeV a k) :=
    continuous_finsetSum (acPairs m) (fun k _ => (ke k.1 m).mul (ke k.2 m))
  exact left.sub (old.mul (leg.div_const ((acPairs m).card:ℝ)))

theorem atGapAtTie {v : ℝ} (qg : 2 ≤ q) (hv : nScore v (2*(3*q)) = 1) :
    atGap q v < 0 := by
  apply sub_neg.mpr
  have h := atStrict qg (by decide : 3 ≤ 3) v
  refine h.trans_le (le_of_not_gt fun gt => ?_)
  have sp : 0 < ((acPairs (2*(3*q)-1)).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (aeNE (show 2 ≤ 2*(3*q)-1 by omega))
  have b : 1 < nScore v (2*(3*q)) := by
    rw [aeScoreIff _ (by omega)]
    simp only [aeCov,sub_pos,aeAvg]
    rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right sp]
    exact gt
  exact b.ne hv.symm

#print axioms atStrict
#print axioms atContinuous
#print axioms atGapAtTie
end Pairing.Work.Growth
