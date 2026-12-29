import GraphLaw
namespace Pairing.Board
noncomputable section
set_option maxHeartbeats 2400000
variable {p q m' : ℕ} {a d k E S : ℝ}
lemma kernelPositive (a : ℝ) {i j : ℕ} (l : 0 < i) (r : 0 < j) : 0<kernel a i j := by
  have b := Nat.gcd_pos_of_pos_left j l
  unfold kernel;positivity
lemma posTotal (n : 2≤m') {w : Fin m' → Fin m' → ℝ} (h : ∀ i j, 0<w i j) :
    0<total w := by
  let i : Fin m' := ⟨0,by omega⟩
  let j : Fin m' := ⟨1,by omega⟩
  have l : i≠j := by simp [i,j]
  have b (i j : Fin m') : 0≤off w i j := by unfold off;split;exact le_rfl;exact (h i j).le
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => b i j) ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun j _ => b i j) ⟨j,Finset.mem_univ _,by simpa [off,l] using h i j⟩

lemma posDenom (pp : 2≤p) (pq : p<q) (a : ℝ) (he : 0<E) (hs : 0<S) :
    0<e p q a E ∧ 0<z p q a S := by
  have p0 : 0<p := by omega
  have g := Nat.le_mul_of_pos_right p (by omega : 0<q)
  have ml : 2≤m p q := by unfold m;omega
  have z0 : 0<m p q := by omega
  have v (i : Fin (m p q)) : 0<b p q a i :=
    mul_pos (by positivity) (kernelPositive a (Nat.succ_pos i.val) (by omega : 0<2*(p*q)))
  have w : 0<total (W p q a) := posTotal ml (fun i j => kernelPositive a (Nat.succ_pos i.val) (Nat.succ_pos j.val))
  have f0 : 0<Z p q a := posTotal ml (fun i j => mul_pos (v i) (v j))
  unfold e z F;constructor <;> positivity

def refineA (r k p u e₀ z₀ : ℝ) := (r-k/p*u)/(e₀*z₀)
theorem refineError (pp : 2≤p) (pq : p<q) (hk : 0<k) (he : 0<E) (hs : 0<S)
    {e₀ z₀ : ℝ} (e0 : 0<e₀) (z0 : 0<z₀) (a : ℝ) :
    let U := scale a p
    let R := ratio a p q k
    let X := x p q a k E S
    let V := e p q a E
    let Z' := z p q a S
    |(A p q a-refineA R k p U e₀ z₀)/U| ≤
     |R-k/p*U| * (|X-1| * e₀*z₀ + |V-e₀| * z₀ + V*|Z'-z₀|)/(V*Z'*e₀*z₀*U) := by
  obtain ⟨v,zp⟩ := posDenom pp pq a he hs
  have p0 : 0<p := by omega
  have up : 0<scale a p := by unfold scale; positivity
  dsimp only
  rw [response pp pq a hk he hs,refineA]
  generalize ratio a p q k-k/(p:ℝ)*scale a p = R
  generalize e p q a E = V at *
  generalize z p q a S = Z' at *
  generalize x p q a k E S = X
  generalize scale a p = U at *
  rw [show (R*X/(V*Z')-R/(e₀*z₀))/U =
    R*((X-1)*e₀*z₀-(V-e₀)*z₀-V*(Z'-z₀))/(V*Z'*e₀*z₀*U) by field_simp;ring,
    abs_div,abs_of_pos (by positivity : 0<V*Z'*e₀*z₀*U),abs_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  simp only [abs_mul,abs_of_pos v,abs_of_pos z0,abs_of_pos e0,le_refl]
#print axioms refineError
end
end Pairing.Board
