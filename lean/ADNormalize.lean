import ACSecond

namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1200000

/-- Two pairwise gcds sharing y have lcm dividing y.
Their common divisor divides the three-label gcd. -/
private theorem adFactor (x y z g : ℕ)
    (cover : ∀ i : ℕ, i ∣ x → i ∣ y → i ∣ z → i ∣ g) :
    Nat.gcd x y * (Nat.gcd x z * Nat.gcd y z) ∣ g*y*z := by
  rw [mul_comm (Nat.gcd x z), ← mul_assoc, ← Nat.gcd_mul_lcm (Nat.gcd x y) (Nat.gcd y z)]
  apply Nat.mul_dvd_mul _ (Nat.gcd_dvd_right x z)
  apply Nat.mul_dvd_mul _ (Nat.lcm_dvd (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left y z))
  apply cover
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

private theorem adOneDiv (x y z g r : ℕ) (gx : g ∣ x) (gp : 0 < g)
    (xp : 0 < x) (yp : 0 < y)
    (cover : ∀ i : ℕ, i ∣ x → i ∣ y → i ∣ z → i ∣ g)
    (eq : r * (Nat.gcd x y * (Nat.gcd x z * Nat.gcd y z)) = x*y*z) :
    x / g ∣ r := by
  have pos := Nat.mul_pos (Nat.gcd_pos_of_pos_left y xp)
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left z xp) (Nat.gcd_pos_of_pos_left z yp))
  apply (Nat.mul_dvd_mul_iff_right gp).mp
  rw [Nat.div_mul_cancel gx]
  apply (Nat.mul_dvd_mul_iff_right pos).mp
  rw [mul_right_comm r g, eq, show x*y*z*g = x*(g*y*z) by ring]
  exact Nat.mul_dvd_mul_left x (adFactor x y z g cover)

/-- Divide all three labels by their common gcd. Each reduced label
divides the observed root, and the largest also divides the graph size. -/
theorem adNormalize {n d : ℕ} (hn : 1 < n) (hd : d ∈ acXs (n-1)) :
    ∃ r a b c : ℕ, d = r^2 ∧ 0 < a ∧ a < b ∧ b < c ∧ c ∣ n ∧ a ∣ r ∧ b ∣ r ∧ c ∣ r := by
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hd
  have ne : i ≠ j := (mem_filter.mp hij).2
  let x := i.val+1
  let y := j.val+1
  let g := Nat.gcd (Nat.gcd x y) n
  let r := acRoot (n-1) i.val j.val
  have xn : x < n := by unfold x; omega
  have yn : y < n := by unfold y; omega
  have xp : 0 < x := Nat.succ_pos _
  have yp : 0 < y := Nat.succ_pos _
  have np : 0 < n := by omega
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ np
  have gn : g ∣ n := Nat.gcd_dvd_right _ _
  have gx : g ∣ x := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have gy : g ∣ y := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have cover : ∀ i : ℕ, i ∣ x → i ∣ y → i ∣ n → i ∣ g :=
    fun _ a b c => Nat.dvd_gcd (Nat.dvd_gcd a b) c
  have eq : r * (Nat.gcd x y * (Nat.gcd x n * Nat.gcd y n)) = x*y*n := by
    unfold r acRoot
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact Nat.div_mul_cancel (dvd_trans (adFactor x y n g cover)
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul gx (dvd_refl _)) (dvd_refl _)))
  have dx := adOneDiv x y n g r gx gp xp yp cover eq
  have dy := adOneDiv y x n g r gy gp yp xp (fun t a b c => cover t b a c)
    (by rw [Nat.gcd_comm y x, mul_comm (Nat.gcd y n), eq, mul_comm x y])
  have dn := adOneDiv n x y g r gn gp np xp (fun t a b c => cover t b c a)
    (by rw [Nat.gcd_comm n x, Nat.gcd_comm n y,
        mul_comm (Nat.gcd y n), mul_left_comm (Nat.gcd x n), eq]; ring)
  have cut {s t : ℕ} (hs : g ∣ s) (ht : g ∣ t) (lt : s < t) : s/g < t/g := by
    apply lt_of_mul_lt_mul_right _ gp.le
    rw [Nat.div_mul_cancel hs, Nat.div_mul_cancel ht]
    exact lt
  have neq : x ≠ y := by
    intro e
    exact ne (Fin.ext (Nat.succ.inj e))
  rcases lt_or_gt_of_ne neq with lt|gt
  · exact ⟨r,x/g,y/g,n/g,rfl,Nat.div_pos (Nat.le_of_dvd xp gx) gp,
      cut gx gy lt,cut gy gn yn,Nat.div_dvd_of_dvd gn,dx,dy,dn⟩
  · exact ⟨r,y/g,x/g,n/g,rfl,Nat.div_pos (Nat.le_of_dvd yp gy) gp,
      cut gy gx gt,cut gx gn xn,Nat.div_dvd_of_dvd gn,dy,dx,dn⟩

#print axioms adNormalize
end Pairing.Work.Growth
