import ADWitness

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000

/-- A common factor on all three labels cancels from the root. -/
private theorem adScaleRoot {m s a b c r : ℕ} {i j : Fin m}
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

private theorem adEight {m : ℕ} {a b c d : Fin m} (ab : a ≠ b)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (f : Fin m → Fin m → ℝ) (pos : ∀ i j, 0 ≤ f i j)
    (sym : ∀ i j, f i j = f j i) (w : ℝ)
    (fab : f a b = w) (fac : f a c = w) (fbc : f b c = w) (fbd : f b d = w) :
    8*w ≤ Study03.total f := by
  let S : Finset (Fin m × Fin m) := {(a,b),(b,a),(a,c),(c,a),(b,c),(c,b),(b,d),(d,b)}
  have card : S.card = 8 := by
    simp [S,card_insert_of_notMem,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,
      Ne.symm bc,Ne.symm bd]
  have eq : ∀ ij ∈ S, Study03.off f ij.1 ij.2 = w := by
    intro ij hij
    simp only [S,mem_insert,mem_singleton] at hij
    rcases hij with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [Study03.off,ab,ac,bc,bd,Ne.symm ab,Ne.symm ac,Ne.symm bc,Ne.symm bd,
      fab,fac,fbc,fbd,sym b a,sym c a,sym c b,sym d b]
  rw [Study03.total, ← Fintype.sum_prod_type']
  calc
    8*w = ∑ _ij ∈ S, w := by rw [sum_const,card,nsmul_eq_mul]; norm_num
    _ = ∑ ij ∈ S, Study03.off f ij.1 ij.2 := (sum_congr rfl eq).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ij _ _ => by
      unfold Study03.off
      split <;> [exact le_rfl; exact pos _ _])

/-- The four pairs at q, 2q, pq and 4q contribute in both orientations. -/
theorem adObserved {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q)
    (ht : 2*p < t) :
    let m := 2*(p*q)-1
    16 * Real.log ((t:ℝ)/(2*p)) ≤ Study03.total (m:=m)
      (fun i j => max (Real.log ((t:ℝ)^2 / (acDen m i j i j:ℝ))) 0) := by
  let m := 2*(p*q)-1
  have pos := hq.pos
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
    apply adScaleRoot ha hb hm
    simp only [Nat.gcd_one_left, Nat.gcd_mul_right_right]
    ring
  have rac : acRoot m a c = 2*p := by
    apply adScaleRoot ha hc hm
    simp only [Nat.gcd_one_left, Nat.gcd_mul_left_right]
    ring
  have rbc : acRoot m b c = 2*p := by
    apply adScaleRoot hb hc hm
    rw [(Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp).symm.gcd_eq_one,
      Nat.gcd_mul_right_right, Nat.gcd_mul_left_right]
    ring
  have rbd : acRoot m b d = 2*p := by
    apply adScaleRoot (show b.val+1 = (2*q)*1 by dsimp [b]; omega) hd
      (show m+1 = (2*q)*p by rw [hm]; ring)
    rw [Nat.gcd_one_left, Nat.gcd_one_left,
      (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) hp).symm.gcd_eq_one]
    ring
  let f := fun i j : Fin m => max (Real.log ((t:ℝ)^2 / (acDen m i j i j:ℝ))) 0
  have sym (i j : Fin m) : f i j = f j i := by
    have e : acRoot m i j = acRoot m j i := by
      unfold acRoot
      rw [Nat.mul_comm (i.val+1) (j.val+1), Nat.gcd_comm (i.val+1) (j.val+1),
        Nat.mul_comm (Nat.gcd (i.val+1) (m+1))]
    unfold f
    rw [acSquareExact,acSquareExact m j i,e]
  let L := Real.log ((t:ℝ)/(2*p))
  have occ {i j : Fin m} (r : acRoot m i j = 2*p) : f i j = 2*L := by
    have hl : 0 ≤ L := Real.log_nonneg ((one_le_div (by positivity : 0 < 2*(p:ℝ))).mpr
      (by exact_mod_cast ht.le))
    unfold f
    rw [acSquareExact,r,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,← div_pow,Real.log_pow,
      Nat.cast_ofNat,max_eq_left (show 0 ≤ 2*L by positivity)]
  have diff (i j : Fin m) (ne : i.val ≠ j.val) : i ≠ j := fun eq => ne (congrArg Fin.val eq)
  have bound := adEight (a:=a) (b:=b) (c:=c) (d:=d)
    (diff _ _ (by dsimp [a,b]; omega)) (diff _ _ (by dsimp [a,c]; omega)) (diff _ _ (by dsimp [a,d]; omega))
    (diff _ _ (by dsimp [b,c]; omega)) (diff _ _ (by dsimp [b,d]; omega)) (diff _ _ (by dsimp [c,d]; omega))
    f (fun _ _ => le_max_right _ _) sym (2*L) (occ rab) (occ rac) (occ rbc) (occ rbd)
  change 16 * L ≤ Study03.total f
  linarith only [bound]

#print axioms adObserved
end Pairing.Work.Growth
