import PIdentity
import Witness03

noncomputable section
namespace Pairing.Work.Growth
open Board Finset Equiv
set_option maxHeartbeats 2400000

private theorem zLeg {n d t : ℕ} (hp : 0 < d) (ht : 0 < t) (h : n = d*t) :
    Arrival.kernel 1 (d-1) (n-1) = 1 / (t:ℝ) := by
  have hn : 0 < n := h.symm ▸ Nat.mul_pos hp ht
  have hd : d ∣ n := ⟨t,h⟩
  rw [Study03.kernelValue,Arrival.size,Arrival.size,← Nat.cast_add_one,← Nat.cast_add_one,Nat.sub_add_cancel hp,
    Nat.sub_add_cancel hn,Nat.gcd_eq_left hd,h]
  push_cast
  field_simp

private theorem zOneTerm {m : ℕ} (σ : Perm (Fin m)) {i j : Fin m}
    (ij : i ≠ j) (a : ℝ) :
    Arrival.kernel a i j * (Arrival.kernel a (σ i) m * Arrival.kernel a (σ j) m)
      ≤ nShuffle a m σ := by
  let f (u v : Fin m) := Study03.off (fun k l => Arrival.kernel a k l) u v *
    Study03.off (fun k l : Fin m => Arrival.kernel a k m * Arrival.kernel a l m) (σ u) (σ v)
  have pos (u v : ℕ) : 0 < Arrival.kernel a u v := by
    rw [Halves.power]
    exact Real.rpow_pos_of_pos (Study03.kn _ _) _
  have nn (u v : Fin m) : 0 ≤ f u v := by
    by_cases h : u = v
    · simp [f,Study03.off,h]
    simp only [f,Study03.off,ite_eq_right h,ite_eq_right (σ.injective.ne h)]
    exact (mul_pos (pos _ _) (mul_pos (pos _ _) (pos _ _))).le
  calc
    _ = f i j := by simp only [f,Study03.off,ite_eq_right ij,ite_eq_right (σ.injective.ne ij)]
    _ ≤ ∑ v, f i v := single_le_sum (fun v _ => nn i v) (mem_univ j)
    _ ≤ ∑ u, ∑ v, f u v :=
      single_le_sum (f:=fun u => ∑ v, f u v) (fun u _ => sum_nonneg (fun v _ => nn u v)) (mem_univ i)

/-- Assign the legs at pq and 2q to the edge joining 1 and 2.
One ordered summand alone is p to the power a times the reference weight. -/
theorem zHighPair {p q : ℕ} (pg : 3 ≤ p) (qg : 0 < q) :
    ∃ σ : Equiv.Perm (Fin (2*(p*q)-1)), ∀ a : ℝ, 0 ≤ a →
      (p:ℝ)^a ≤ nShuffle a (2*(p*q)-1) σ / (Study03.unit3 p)^a := by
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
  have l : Arrival.kernel 1 i j = 1 / (2:ℝ) := by
    simpa only [Nat.cast_ofNat] using zLeg (n:=2) (d:=1) (t:=2) (by decide) (by decide) rfl
  have r : Arrival.kernel 1 u m = 1 / (2:ℝ) := by
    simpa only [Nat.cast_ofNat] using zLeg (n:=2*(p*q)) (d:=p*q) (t:=2)
      (by omega) (by decide) (by ring)
  have s : Arrival.kernel 1 v m = 1 / (p:ℝ) :=
    zLeg (d:=2*q) (by omega) (by omega) (by ring)
  have base : 0 < Study03.unit3 p := by unfold Study03.unit3; positivity
  refine ⟨σ,?_⟩
  intro a _
  apply (le_div_iff₀ (Real.rpow_pos_of_pos base a)).mpr
  apply le_trans _ (zOneTerm σ ij a)
  rw [si,sj,Halves.power a,Halves.power a,Halves.power a,l,r,s,
      ← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  unfold Study03.unit3
  field_simp

#print axioms zHighPair
end Pairing.Work.Growth
