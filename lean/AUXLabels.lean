import ADOrder

namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
variable {p q m : ℕ}

/- The proof of adNormalize in ADNormalize forgets which labels achieved
a square. Adapt its two local gcd calculations, retaining the common
factor and the order of the three labels for an equality classification. -/
/-- Two pairwise gcds sharing y have lcm dividing y.
Their common divisor divides the three-label gcd. -/
private theorem auxFactor (x y z g : ℕ)
    (cover : ∀ i : ℕ, i ∣ x → i ∣ y → i ∣ z → i ∣ g) :
    Nat.gcd x y * (Nat.gcd x z * Nat.gcd y z) ∣ g*y*z := by
  rw [mul_comm (Nat.gcd x z), ← mul_assoc, ← Nat.gcd_mul_lcm (Nat.gcd x y) (Nat.gcd y z)]
  apply Nat.mul_dvd_mul _ (Nat.gcd_dvd_right x z)
  apply Nat.mul_dvd_mul _ (Nat.lcm_dvd (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left y z))
  apply cover
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

private theorem auxOneDiv (x y z g r : ℕ) (gx : g ∣ x) (gp : 0 < g)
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
  exact Nat.mul_dvd_mul_left x (auxFactor x y z g cover)


private theorem auxReduce {i j : Fin m} :
    ∃ g u v w : ℕ, i.val+1 = g*u ∧ j.val+1 = g*v ∧ m+1 = g*w ∧
      u < w ∧ v < w ∧ u ∣ acRoot m i j ∧ v ∣ acRoot m i j ∧ w ∣ acRoot m i j := by
  let n := m+1
  let x := i.val+1
  let y := j.val+1
  let g := Nat.gcd (Nat.gcd x y) n
  let r := acRoot m i.val j.val
  have xn : x < n := by unfold n x; omega
  have yn : y < n := by unfold n y; omega
  have xp : 0 < x := Nat.succ_pos _
  have yp : 0 < y := Nat.succ_pos _
  have np : 0 < n := Nat.succ_pos _
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ np
  have gn : g ∣ n := Nat.gcd_dvd_right _ _
  have gx : g ∣ x := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have gy : g ∣ y := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have cover : ∀ i : ℕ, i ∣ x → i ∣ y → i ∣ n → i ∣ g :=
    fun _ a b c => Nat.dvd_gcd (Nat.dvd_gcd a b) c
  have eq : r * (Nat.gcd x y * (Nat.gcd x n * Nat.gcd y n)) = x*y*n := by
    unfold r acRoot
    exact Nat.div_mul_cancel (dvd_trans (auxFactor x y n g cover)
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul gx (dvd_refl _)) (dvd_refl _)))
  have dx := auxOneDiv x y n g r gx gp xp yp cover eq
  have dy := auxOneDiv y x n g r gy gp yp xp (fun t a b c => cover t b a c)
    (by rw [Nat.gcd_comm y x, mul_comm (Nat.gcd y n), eq, mul_comm x y])
  have dn := auxOneDiv n x y g r gn gp np xp (fun t a b c => cover t b c a)
    (by rw [Nat.gcd_comm n x, Nat.gcd_comm n y,
        mul_comm (Nat.gcd y n), mul_left_comm (Nat.gcd x n), eq]; ring)
  have cut {s t : ℕ} (hs : g ∣ s) (ht : g ∣ t) (lt : s < t) : s/g < t/g := by
    apply lt_of_mul_lt_mul_right _ gp.le
    rw [Nat.div_mul_cancel hs, Nat.div_mul_cancel ht]
    exact lt
  exact ⟨g,x/g,y/g,n/g,(Nat.mul_div_cancel' gx).symm,(Nat.mul_div_cancel' gy).symm,
    (Nat.mul_div_cancel' gn).symm,cut gx gn xn,cut gy gn yn,dx,dy,dn⟩

private theorem auxDiv {d : ℕ} (hp : p.Prime) (dv : d ∣ 2*p) :
    d = 1 ∨ d = 2 ∨ d = p ∨ d = 2*p := by
  by_cases even : 2 ∣ d
  · obtain ⟨e,rfl⟩ := even
    rcases (Nat.dvd_prime hp).mp ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp dv)
      with h|h <;> simp [h]
  · have cop := Nat.prime_two.coprime_iff_not_dvd.mpr even
    rcases (Nat.dvd_prime hp).mp (cop.symm.dvd_of_dvd_mul_left dv) with h|h <;> simp [h]

/-- A maximal triangle either uses two distinct labels from {q,2q,pq}
or uses {2q,4q}. The first case has reduced largest label 2p, the
second has reduced largest label p. Neither needs q to be prime. -/
theorem auTopLabels {i j : Fin m} (hp : p.Prime) (pg : 3 ≤ p)
    (hm : m+1 = q*(2*p)) (ne : i ≠ j) (hr : acRoot m i j = 2*p) :
    ((i.val+1 = q ∨ i.val+1 = 2*q ∨ i.val+1 = p*q) ∧
      (j.val+1 = q ∨ j.val+1 = 2*q ∨ j.val+1 = p*q)) ∨
    ((i.val+1 = 2*q ∨ i.val+1 = 4*q) ∧ (j.val+1 = 2*q ∨ j.val+1 = 4*q)) := by
  obtain ⟨g,u,v,w,e₁,e₂,e₃,h₁,h₂,d₁,d₂,d₃⟩ := auxReduce (i:=i) (j:=j)
  rw [hr] at d₁ d₂ d₃
  have uo := auxDiv hp d₁
  have vo := auxDiv hp d₂
  have wo := auxDiv hp d₃
  have une : u ≠ v := fun e => ne (Fin.ext (Nat.succ.inj (e₁.trans (by rw [e,← e₂]))))
  have h : 2 < w := by omega
  have wp : 0 < w := by omega
  have eq : g*w = q*(2*p) := e₃.symm.trans hm
  rcases (show w = p ∨ w = 2*p by omega) with ew|ew
  · right
    have eg : g = 2*q := Nat.eq_of_mul_eq_mul_right wp (eq.trans (by rw [ew]; ring))
    rw [e₁,e₂,eg]
    have cases {x : ℕ} (hx : x = 1 ∨ x = 2 ∨ x = p ∨ x = 2*p) (lo : x < w) :
        2*q*x = 2*q ∨ 2*q*x = 4*q := by
      rcases (show x = 1 ∨ x = 2 by omega) with h|h
      · left; rw [h,mul_one]
      · right; rw [h]; ring
    exact ⟨cases uo h₁,cases vo h₂⟩
  · left
    have eg : g = q := Nat.eq_of_mul_eq_mul_right wp (eq.trans (by rw [ew]))
    rw [e₁,e₂,eg]
    have cases {x : ℕ} (hx : x = 1 ∨ x = 2 ∨ x = p ∨ x = 2*p) (lo : x < w) :
        q*x = q ∨ q*x = 2*q ∨ q*x = p*q := by
      rcases (show x = 1 ∨ x = 2 ∨ x = p by omega) with h|h|h <;> simp [h,mul_comm]
    exact ⟨cases uo h₁,cases vo h₂⟩

#print axioms auTopLabels
end Pairing.Work.Growth
