import AALinear
import ZMain

noncomputable section
namespace Pairing.Work.Growth
open Finset Equiv
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {m : ℕ}

private theorem aaLeftTerm (σ : Perm (Fin m)) (y : ℝ) (i j : Fin m) :
    0 ≤ if i=j then (0:ℝ) else max (y - (-Real.log (zAtom σ i j))) 0 := by
  split
  · exact le_rfl
  · exact le_max_right _ _

private theorem aaLeftNonneg (σ : Perm (Fin m)) (y : ℝ) : 0 ≤ aaOne σ y :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => aaLeftTerm σ y i j

/-- At the cutoff, the observed hinges all vanish while the witness
    permutation contributes a positive term to the mean. -/
theorem aaLeftCriterion {c : ℝ} (cp : 0 < c)
    (cap : ∀ a b : Fin m, a ≠ b → zAtom 1 a b ≤ c)
    {σ : Perm (Fin m)} {i j : Fin m} (ne : i ≠ j) (high : c < zAtom σ i j) :
    aaG m (-Real.log c) < 0 ∧ ∀ y : ℝ, y ≤ -Real.log c → aaG m y ≤ 0 := by
  have van (y : ℝ) (hy : y ≤ -Real.log c) : aaOne (1 : Perm (Fin m)) y = 0 := by
    unfold aaOne
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    split
    · rfl
    · rename_i h
      have k := Real.log_le_log (zAtomPos 1 a b) (cap a b h)
      exact max_eq_right (sub_nonpos.mpr (hy.trans (neg_le_neg k)))
  have witness : 0 < aaOne σ (-Real.log c) := by
    let f := fun a b : Fin m =>
      if a=b then (0:ℝ) else max (-Real.log c - (-Real.log (zAtom σ a b))) 0
    have nn (a b : Fin m) : 0 ≤ f a b := aaLeftTerm σ _ a b
    have hit : 0 < f i j := by
      rw [show f i j = max (-Real.log c - (-Real.log (zAtom σ i j))) 0 by
        simp [f,ne]]
      exact (sub_pos.mpr (neg_lt_neg (Real.log_lt_log cp high))).trans_le (le_max_left _ _)
    calc
      0 < f i j := hit
      _ ≤ ∑ b, f i b := single_le_sum (fun b _ => nn i b) (mem_univ j)
      _ ≤ ∑ a, ∑ b, f a b :=
        single_le_sum (f:=fun a => ∑ b, f a b) (fun a _ => sum_nonneg fun b _ => nn a b)
          (mem_univ i)
  constructor
  · rw [aaG,van _ le_rfl,sub_neg]
    apply div_pos _ (by positivity)
    exact witness.trans_le
      (single_le_sum (fun τ _ => aaLeftNonneg τ (-Real.log c)) (mem_univ σ))
  · intro y hy
    rw [aaG,van _ hy,sub_nonpos]
    exact div_nonneg (sum_nonneg fun τ _ => aaLeftNonneg τ y) (by positivity)

private theorem aaLeftLeg {n d t : ℕ} (hp : 0 < d) (ht : 0 < t) (h : n = d*t) :
    Arrival.kernel 1 (d-1) (n-1) = 1 / (t:ℝ) := by
  have hn : 0 < n := h.symm ▸ Nat.mul_pos hp ht
  have hd : d ∣ n := ⟨t,h⟩
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,
    Nat.sub_add_cancel hp,Nat.sub_add_cancel hn,Nat.gcd_eq_left hd,h]
  push_cast
  field_simp


/-- As in zHighPair, assign the legs at pq and 2q to the edge {1,2}.
    Here the witness is an individual atom and its exact weight. -/
theorem aaLeftShuffle {p q : ℕ} (pg : 3 ≤ p) (qg : 0 < q) :
    let m := 2*(p*q)-1
    ∃ (σ : Perm (Fin m)) (i j : Fin m), i ≠ j ∧ zAtom σ i j = 1/(4*(p:ℝ)) := by
  let m := 2*(p*q)-1
  have big : 2*q < p*q := Nat.mul_lt_mul_of_pos_right pg qg
  let i : Fin m := ⟨0,by unfold m; omega⟩
  let j : Fin m := ⟨1,by unfold m; omega⟩
  let u : Fin m := ⟨p*q-1,by unfold m; omega⟩
  let v : Fin m := ⟨2*q-1,by unfold m; omega⟩
  have ij : i ≠ j := by simp [i,j]
  have uv : u ≠ v := by simp [u,v]; omega
  let σ : Perm (Fin m) := (swap i u).trans (swap (swap i u j) v)
  have d : u ≠ swap i u j := by simpa using (swap i u).injective.ne ij
  have si : σ i = u := by simp [σ,swap_apply_of_ne_of_ne d uv]
  have sj : σ j = v := by simp [σ]
  have l : Arrival.kernel 1 i j = 1/(2:ℝ) := by
    simpa only [Nat.cast_ofNat] using aaLeftLeg (n:=2) (d:=1) (t:=2)
      (by decide) (by decide) rfl
  have r : Arrival.kernel 1 u m = 1/(2:ℝ) := by
    simpa only [Nat.cast_ofNat] using aaLeftLeg (n:=2*(p*q)) (d:=p*q) (t:=2)
      (by omega) (by decide) (by ring)
  have s : Arrival.kernel 1 v m = 1/(p:ℝ) :=
    aaLeftLeg (d:=2*q) (by omega) (by omega) (by ring)
  refine ⟨σ,i,j,ij,?_⟩
  rw [zAtom,si,sj,l,r,s]
  have pp : 0 < p := by omega
  field_simp
  ring

/-- At the observed triangle cap the first-hinge gap is strictly negative.
    It is nonpositive at every smaller x. -/
theorem aaLeft {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    ∃ x : ℝ, aaG m x < 0 ∧ ∀ y : ℝ, y ≤ x → aaG m y ≤ 0 := by
  let m := 2*(p*q)-1
  let c := 1/(4*(p:ℝ)^2)
  have pp : 0 < p := hp.pos
  have cp : 0 < c := by unfold c; positivity
  have cap (a b : Fin m) (ne : a ≠ b) : zAtom 1 a b ≤ c :=
    zTriangle hp hq pg le a.isLt b.isLt (fun e => ne (Fin.ext e))
  obtain ⟨σ,i,j,ne,w⟩ := aaLeftShuffle pg hq.pos
  have high : c < zAtom σ i j := by
    rw [w]
    have pr : (3:ℝ) ≤ p := by exact_mod_cast pg
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact ⟨-Real.log c,aaLeftCriterion cp cap ne high⟩

#print axioms aaLeftCriterion
#print axioms aaLeftShuffle
#print axioms aaLeft
end Pairing.Work.Growth
