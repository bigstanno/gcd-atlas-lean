import AUXLabels

namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3500000
variable {p q m : ℕ}

/-- The discrete lower bound on the observed denominator follows
from the separation theorem for the first two squares. -/
private theorem auxLower (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    ∀ k ∈ acPairs m, (2*p)^2 ≤ acDen m k.1 k.2 k.1 k.2 := by
  intro m k hk
  rw [acSquareExact]
  have ord := adOrder hp hq pg le
  have mem : (acRoot m k.1 k.2)^2 ∈ acXs m := mem_image.mpr ⟨k,hk,rfl⟩
  rcases ord.2.2.2.1 _ mem with eq|ge
  · exact eq.ge
  · exact ord.2.2.1.le.trans ge

/- Repeat the common-scale witness calculation of ADObserved for
the reverse inclusion. The forward inclusion uses auTopLabels. -/
private theorem auxScaleRoot {m s a b c r : ℕ} {i j : Fin m}
    (si : i.val+1 = s*a) (sj : j.val+1 = s*b) (sm : m+1 = s*c)
    (eq : a*b*c = r * (Nat.gcd a b * (Nat.gcd a c * Nat.gcd b c))) :
    acRoot m i j = r := by
  unfold acRoot
  apply Nat.div_eq_of_eq_mul_left
  · exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
        (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)))
  · rw [si,sj,sm,Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left]
    calc
      s*a*(s*b)*(s*c) = s^3*(a*b*c) := by ring
      _ = _ := by rw [eq]; ring


private theorem auxIn {i j a b c d : Fin m} (ne : i ≠ j)
    (h : ((i = a ∨ i = b ∨ i = c) ∧ (j = a ∨ j = b ∨ j = c)) ∨
      ((i = b ∨ i = d) ∧ (j = b ∨ j = d))) :
    (i,j) ∈ ({(a,b),(b,a),(a,c),(c,a),(b,c),(c,b),(b,d),(d,b)} : Finset _) := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rcases h₁ with rfl|rfl|rfl <;> rcases h₂ with h|h|h <;> simp_all
  · rcases h₁ with rfl|rfl <;> rcases h₂ with h|h <;> simp_all

/-- The exact count needs only positivity of the common scale q. -/
theorem auEightScale (hp : p.Prime) (pg : 3 ≤ p) (pos : 0 < q) :
    let m := 2*(p*q)-1
    ((acPairs m).filter (fun k => acDen m k.1 k.2 k.1 k.2 = (2*p)^2)).card = 8 := by
  intro m
  have p4 : p ≠ 4 := by
    intro e
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp
  have pq : 2*q < p*q := Nat.mul_lt_mul_of_pos_right (by omega) pos
  have pq4 : p*q ≠ 4*q := fun e => p4 (Nat.eq_of_mul_eq_mul_right pos e)
  have hm : m+1 = q*(2*p) := by
    unfold m
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*(p*q))]
    ring
  let a : Fin m := ⟨q-1, by unfold m; omega⟩
  let b : Fin m := ⟨2*q-1, by unfold m; omega⟩
  let c : Fin m := ⟨p*q-1, by unfold m; omega⟩
  let d : Fin m := ⟨4*q-1, by unfold m; omega⟩
  have ha : a.val+1 = q*1 := by simp [a, Nat.sub_add_cancel pos]
  have hb : b.val+1 = q*2 := by dsimp [b]; omega
  have hc : c.val+1 = q*p := by dsimp [c]; rw [Nat.mul_comm q]; omega
  have hd : d.val+1 = (2*q)*2 := by dsimp [d]; omega
  have rab : acRoot m a b = 2*p := by
    apply auxScaleRoot ha hb hm
    simp only [Nat.gcd_one_left, Nat.gcd_mul_right_right]
    ring
  have rac : acRoot m a c = 2*p := by
    apply auxScaleRoot ha hc hm
    simp only [Nat.gcd_one_left, Nat.gcd_mul_left_right]
    ring
  have rbc : acRoot m b c = 2*p := by
    apply auxScaleRoot hb hc hm
    rw [(Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp).symm.gcd_eq_one,
      Nat.gcd_mul_right_right, Nat.gcd_mul_left_right]
    ring
  have rbd : acRoot m b d = 2*p := by
    apply auxScaleRoot (show b.val+1 = (2*q)*1 by dsimp [b]; omega) hd
      (show m+1 = (2*q)*p by rw [hm]; ring)
    rw [Nat.gcd_one_left, Nat.gcd_one_left,
      (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp).symm.gcd_eq_one]
    ring

  rw [Nat.mul_comm q p] at hc
  have ab : a ≠ b := by rw [Ne,Fin.ext_iff]; omega
  have ac : a ≠ c := by rw [Ne,Fin.ext_iff]; omega
  have ad : a ≠ d := by rw [Ne,Fin.ext_iff]; omega
  have bc : b ≠ c := by rw [Ne,Fin.ext_iff]; omega
  have bd : b ≠ d := by rw [Ne,Fin.ext_iff]; omega
  have cd : c ≠ d := by rw [Ne,Fin.ext_iff]; omega
  let S : Finset (Fin m × Fin m) := {(a,b),(b,a),(a,c),(c,a),(b,c),(c,b),(b,d),(d,b)}
  have card : S.card = 8 := by
    simp [S,card_insert_of_notMem,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,
      Ne.symm bc,Ne.symm bd]
  have sym (i j : Fin m) : acRoot m i j = acRoot m j i := by
    unfold acRoot
    rw [Nat.mul_comm (i.val+1) (j.val+1), Nat.gcd_comm (i.val+1) (j.val+1),
      Nat.mul_comm (Nat.gcd (i.val+1) (m+1))]
  have eq : (acPairs m).filter (fun k => acDen m k.1 k.2 k.1 k.2 = (2*p)^2) = S := by
    ext ⟨i,j⟩
    simp only [acPairs,mem_filter,mem_univ,true_and,acSquareExact]
    constructor
    · rintro ⟨ne,hr⟩
      have hit : acRoot m i j = 2*p := by nlinarith
      have hh := auTopLabels hp pg hm ne hit
      have ha' (z : Fin m) : z.val+1 = q ↔ z = a := by rw [Fin.ext_iff]; omega
      have hb' (z : Fin m) : z.val+1 = 2*q ↔ z = b := by rw [Fin.ext_iff]; omega
      have hc' (z : Fin m) : z.val+1 = p*q ↔ z = c := by rw [Fin.ext_iff]; omega
      have hd' (z : Fin m) : z.val+1 = 4*q ↔ z = d := by rw [Fin.ext_iff]; omega
      simp only [ha',hb',hc',hd'] at hh
      exact auxIn ne hh
    · intro h
      simp only [S,mem_insert,mem_singleton,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      all_goals simp [ab,ac,bc,bd,Ne.symm ab,Ne.symm ac,Ne.symm bc,Ne.symm bd,
        sym b a,sym c a,sym c b,sym d b,rab,rac,rbc,rbd]
  rw [eq,card]

/-- The smallest denominator and its multiplicity. Equality of the two
odd primes is allowed here. -/
theorem auMinimum (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) :
    let m := 2*(p*q)-1
    (∀ k ∈ acPairs m, (2*p)^2 ≤ acDen m k.1 k.2 k.1 k.2) ∧
      ((acPairs m).filter (fun k => acDen m k.1 k.2 k.1 k.2 = (2*p)^2)).card = 8 :=
  ⟨auxLower hp hq pg le, auEightScale hp pg hq.pos⟩

theorem auMax (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (lt : p < q) :
    let m := 2*(p*q)-1
    ∀ k ∈ acPairs m, (2*p)^2 ≤ acDen m k.1 k.2 k.1 k.2 :=
  (auMinimum hp hq pg lt.le).1

theorem auEight (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (lt : p < q) :
    let m := 2*(p*q)-1
    ((acPairs m).filter (fun k => acDen m k.1 k.2 k.1 k.2 = (2*p)^2)).card = 8 :=
  (auMinimum hp hq pg lt.le).2

#print axioms auMinimum
#print axioms auMax
#print axioms auEightScale
#print axioms auEight
end Pairing.Work.Growth
