import AVSGap
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

private theorem scale {i : Fin m} {s b c r : ℕ} (si : i.val+1 = s*b) (sm : m+1 = s*c)
    (eq : b*c = r * (Nat.gcd b c)^2) : aaDen i m = r := by
  unfold aaDen
  apply Nat.div_eq_of_eq_mul_left
  · exact pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)) _
  rw [si,sm,Nat.gcd_mul_left]
  calc
    s*b*(s*c) = s^2*(b*c) := by ring
    _ = _ := by rw [eq]; ring

/-- The four labels of incoming denominator below 3p. -/
theorem avsLegs (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (far : 3*p ≤ q) :
    let m := 2*(p*q)-1
    ∃ u v x y : Fin m, aaDen u m = 2 ∧ aaDen v m = p ∧ aaDen x m = 2*p ∧
      aaDen y m = 2*p ∧ x ≠ y ∧
      ∀ i : Fin m, i ≠ u → i ≠ v → i ≠ x → i ≠ y → 3*p ≤ aaDen i m := by
  intro m
  have pos := hq.pos
  have pq : 2*q < p*q := Nat.mul_lt_mul_of_pos_right (by omega) pos
  have hm : m+1 = q*(2*p) := by
    unfold m
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*(p*q))]
    ring
  let u : Fin m := ⟨p*q-1,by unfold m; omega⟩
  let v : Fin m := ⟨2*q-1,by unfold m; omega⟩
  let x : Fin m := ⟨q-1,by unfold m; omega⟩
  let y : Fin m := ⟨4*q-1,by unfold m; omega⟩
  have hu : aaDen u m = 2 := by
    apply scale (show u.val+1=q*p by dsimp [u]; rw [mul_comm q]; omega) hm
    rw [Nat.gcd_mul_left_right]; ring
  have hv : aaDen v m = p := by
    apply scale (show v.val+1=q*2 by dsimp [v]; omega) hm
    rw [Nat.gcd_mul_right_right]; ring
  have hx : aaDen x m = 2*p := by
    apply scale (show x.val+1=q*1 by dsimp [x]; omega) hm
    rw [Nat.gcd_one_left]; ring
  have hy : aaDen y m = 2*p := by
    apply scale (show y.val+1=(2*q)*2 by dsimp [y]; omega)
      (show m+1=(2*q)*p by rw [hm]; ring)
    rw [(Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp).symm.gcd_eq_one]
    ring
  have xy : x ≠ y := by rw [Ne,Fin.ext_iff]; dsimp [x,y]; omega
  refine ⟨u,v,x,y,hu,hv,hx,hy,xy,?_⟩
  obtain ⟨f,inj,mem,den⟩ := adLeg hp hq pg (by omega)
  let E : Finset (ℕ × ℕ) := {(2,0),(p,0),(p,1),(2*p,0)}
  have hit (i : Fin m) (h : aaDen i m < 3*p) : f i ∈ E := by
    rcases mem_insert.mp (mem i) with e|e
    · simp [E,e]
    have d := (mem_product.mp e).1
    simp only [adTail,mem_insert,mem_singleton] at d
    have t := Nat.le_mul_of_pos_left q hp.pos
    rw [den] at h
    have ub := Nat.le_mul_of_pos_right (f i).1 (show 0 < (f i).2+1 by omega)
    have l : (f i).1 = p ∨ (f i).1 = 2*p := by omega
    have b : (f i).2 < 2 := by
      by_contra! h'
      have := Nat.mul_le_mul (by omega : p ≤ (f i).1) (by omega : 3 ≤ (f i).2+1)
      omega
    rcases l with e|e
    · rcases (show (f i).2 = 0 ∨ (f i).2 = 1 by omega) with j|j
      · simp [E,show f i = (p,0) from Prod.ext e j]
      · simp [E,show f i = (p,1) from Prod.ext e j]
    · have j : (f i).2 = 0 := by
        by_contra z
        have := Nat.mul_le_mul e.ge (by omega : 2 ≤ (f i).2+1)
        omega
      simp [E,show f i = (2*p,0) from Prod.ext e j]
  have uv : u ≠ v := fun h => by rw [h,hv] at hu; omega
  have ux : u ≠ x := fun h => by rw [h,hx] at hu; omega
  have uy : u ≠ y := fun h => by rw [h,hy] at hu; omega
  have vx : v ≠ x := fun h => by rw [h,hx] at hv; omega
  have vy : v ≠ y := fun h => by rw [h,hy] at hv; omega
  intro i iu iv ix iy
  by_contra! h
  let T : Finset (Fin m) := {i,u,v,x,y}
  have sz : T.card = 5 := by simp [T,iu,iv,ix,iy,uv,ux,uy,vx,vy,xy]
  have sub : T.image f ⊆ E := by
    refine image_subset_iff.mpr fun j hj => hit j ?_
    simp only [T,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> omega
  have b := card_le_card sub
  rw [card_image_of_injective _ inj,sz] at b
  have c : E.card = 4 := by
    simp [E,show 2 ≠ p by omega,show 2 ≠ 2*p by omega,show p ≠ 2*p by omega]
  omega

#print axioms avsLegs
end Pairing.Work.Growth
