import AVBHarm
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {q k d h m : ℕ}

private theorem avbuCell (i j m : ℕ) :
    Arrival.kernel 1 i j * (Arrival.kernel 1 i m * Arrival.kernel 1 j m) =
    (((Nat.gcd (i+1) (j+1):ℝ) * (Nat.gcd (i+1) (m+1):ℝ) * Nat.gcd (j+1) (m+1)) /
      ((↑(i+1:ℕ):ℝ) * ↑(j+1:ℕ) * ↑(m+1:ℕ)))^2 := by
  rw [Study03.kernelValue,Study03.kernelValue,Study03.kernelValue,
    ← Arrival.castSize,← Arrival.castSize,← Arrival.castSize]
  rw [div_pow]
  field_simp


private def avbuPrice (q j : ℕ) := (30:ℝ)^(2/3:ℝ) / avbN q * (avbWeight q j * abHit 1 j)
private theorem avbuBW (hq : q.Prime) (i j : Fin (6*q-1)) (hy : q ∣ i.val+1)
    (nd : ¬ q ∣ j.val+1) :
    Arrival.kernel (1/3) i j * (Arrival.kernel (1/3) i (6*q-1) * Arrival.kernel (1/3) j (6*q-1))
    ≤ avbuPrice q j := by
  have hi := i.isLt
  let n := 6*q
  have np : 0 < n := by unfold n; have := hq.pos; omega
  obtain ⟨k,hk⟩ := hy
  have cp : Nat.Coprime (j.val+1) q := (hq.coprime_iff_not_dvd.mpr nd).symm
  have gd : Nat.gcd (i.val+1) (j.val+1) ≤ 5 := by
    have kl : k ≤ 5 := by
      have g : q*k < q*6 := by rw [Nat.mul_comm q 6]; omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left hq.pos).mp g)
    have kp : 0 < k := by by_contra! e; rw [show k=0 by omega,mul_zero] at hk; omega
    rw [hk,Nat.gcd_comm,cp.symm.gcd_mul_left_cancel_right,Nat.gcd_comm]
    exact (Nat.gcd_le_left _ kp).trans kl

  have g2 : Nat.gcd (j.val+1) n ≤ 6 := by
    rw [show n=6*q by rfl,cp.symm.gcd_mul_right_cancel_right]
    exact Nat.gcd_le_right _ (by decide)
  have g1 := Nat.gcd_le_left n (Nat.succ_pos i.val)
  have u : (Nat.gcd (i.val+1) (j.val+1):ℝ)*Nat.gcd (i.val+1) n*Nat.gcd (j.val+1) n ≤
      5 * (↑(i.val+1:ℕ):ℝ) * 6 := by
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul gd g1) g2
  rw [Halves.power (1/3), Halves.power (1/3), Halves.power (1/3),
      ← Real.mul_rpow (Study03.kn _ _).le (Study03.kn _ _).le,
      ← Real.mul_rpow (Study03.kn _ _).le (mul_pos (Study03.kn _ _) (Study03.kn _ _)).le,
      avbuCell,Nat.sub_add_cancel np,← Real.rpow_natCast_mul (by positivity),
      show (↑(2:ℕ):ℝ)*(1/3)=2/3 by norm_num]
  refine (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right u (by positivity)) (by norm_num)).trans ?_
  rw [show 5 * (↑(i.val+1:ℕ):ℝ) * 6 / ((↑(i.val+1:ℕ):ℝ)*(↑(j.val+1:ℕ):ℝ)*n) =
    30/((↑(j.val+1:ℕ):ℝ)*n) by field_simp; ring,
    Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  have z : (n:ℝ)^(2/3:ℝ) = avbN q * avbN q := by
    unfold avbN n
    rw [← Real.rpow_add (by positivity),show (1:ℝ)/3+1/3=2/3 by norm_num]
  rw [z,avbuPrice,avbWeight,abHit,ite_eq_left (one_dvd _),mul_one]
  exact le_of_eq (by ring)

theorem avbuMixed (hq : q.Prime) :
    aufRetained q (1/3) - atObs 6 (1/3) ≤ (30:ℝ)^(5/3:ℝ) / avbN q := by
  let a := (1:ℝ)/3
  let T := (acPairs (6*q-1)).filter (fun k => q ∣ k.1.val+1 ∧ q ∣ k.2.val+1)
  have eq : atObs 6 a = ∑ k ∈ T, aeW a k * aeV a k := by
    have h := auhCopy (p:=3) (by decide) hq.pos a
    dsimp only at h
    rw [show 2*(3*q)=6*q by ring] at h
    exact h
  have sub : T ⊆ aufPairs q := by
    intro k h
    obtain ⟨hk,hi,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hk,Or.inl hi⟩
  rw [eq,aufRetained,← sum_sdiff sub,add_sub_cancel_right]
  let m := 6*q-1
  let S := (univ : Finset (Fin m)).filter (fun i => q ∣ i.val+1)
  have c : S.card = 5 := by
    refine Eq.trans ?_ (atLabels q hq.pos)
    apply card_bij (fun i _ => i.val)
    · exact fun i hi => mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => Fin.ext h
    · intro j hj
      exact ⟨⟨j,mem_range.mp (mem_filter.mp hj).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
  let f (i j : Fin m) := if i ∈ S then avbuPrice q j.val else 0
  have fp (i j : Fin m) : 0 ≤ f i j := by
    unfold f
    split
    · unfold avbuPrice avbN avbWeight abHit
      split <;> unfold avbN <;> positivity
    · exact le_rfl
  have cap (k : Fin m × Fin m) (h : k ∈ aufPairs q \ T) :
      aeW a k * aeV a k ≤ f k.1 k.2 + f k.2 k.1 := by
    obtain ⟨r,miss⟩ := mem_sdiff.mp h
    obtain ⟨hk,hit⟩ := mem_filter.mp r
    rcases hit with u|u
    · apply le_add_of_le_of_nonneg _ (fp _ _)
      rw [show f k.1 k.2 = avbuPrice q k.2 by unfold f; rw [ite_eq_left (show k.1 ∈ S from mem_filter.mpr ⟨mem_univ _,u⟩)]]
      exact avbuBW hq k.1 k.2 u (fun v => miss (mem_filter.mpr ⟨hk,u,v⟩))
    · apply le_add_of_nonneg_of_le (fp _ _)
      rw [show f k.2 k.1 = avbuPrice q k.1 by unfold f; rw [ite_eq_left (show k.2 ∈ S from mem_filter.mpr ⟨mem_univ _,u⟩)]]
      have e : Arrival.kernel a k.1 k.2 = Arrival.kernel a k.2 k.1 := by
        rw [Halves.power a,Halves.power a,Study03.kernelValue,Study03.kernelValue,
          Nat.gcd_comm,mul_comm (Arrival.size k.1)]
      rw [aeW,aeV,e,mul_comm (Arrival.kernel a k.1 m)]
      exact avbuBW hq k.2 k.1 u (fun v => miss (mem_filter.mpr ⟨hk,v,u⟩))
  have t : (∑ i : Fin m, ∑ j : Fin m, f i j) ≤
      5 * ((30:ℝ)^(2/3:ℝ) / avbN q * (3 / (↑(1:ℕ):ℝ))) := by
    rw [sum_comm]
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,c,
      Nat.cast_ofNat,← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (avbuPrice q)]
    unfold avbuPrice
    rw [← mul_sum]
    have := avbNPos hq.pos
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (avbProgUpper hq.pos (by decide : 0 < 1)) (by positivity)) (by norm_num)
  apply (sum_le_sum cap).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ =>
    add_nonneg (fp k.1 k.2) (fp k.2 k.1))).trans
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,
      sum_comm (f:=fun i j => f j i)]
  rw [show (5:ℝ)/3=1+2/3 by norm_num,Real.rpow_add (by norm_num : (0:ℝ) < 30), Real.rpow_one]
  rw [Nat.cast_one,div_one] at t
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [t]


#print axioms avbuMixed

theorem avbuApproach :
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      atObs 6 (1/3) / (atObs 6 (1/3) + avbClosed) < atObs 6 (1/3) / atObs (6*q) (1/3) := by
  have grow : Tendsto (fun q : ℕ => (↑(6*q:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f:=id) (fun q => (show q ≤ 6*q by omega)) tendsto_id)
  obtain ⟨Q,r⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp grow).eventually
    (eventually_gt_atTop (((30:ℝ)^(5/3:ℝ) / 6) * avbZ (5/3))))
  refine ⟨max 5 Q,fun q hq l => ?_⟩
  have a := r q (by omega)
  change ((30:ℝ)^(5/3:ℝ) / 6) * avbZ (5/3) < Real.log (↑(6*q:ℕ):ℝ) at a
  have zp : 0 < avbZ (5/3) := by
    have s := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 5/3)
    exact lt_of_lt_of_le (by norm_num : 0 < 1 / ((1:ℕ):ℝ)^(5/3:ℝ))
      (s.le_tsum 1 (fun _ _ => by positivity))
  have b : (30:ℝ)^(5/3:ℝ) / avbN q < avbClosed - aufOrdinary q (1/3) := by
    refine lt_of_lt_of_le ?_ (avbLogGap hq).2
    have := avbNPos hq.pos
    unfold avbN at this ⊢
    rw [mul_comm _ (avbZ (5/3)),← div_div,div_lt_div_iff_of_pos_right this,lt_div_iff₀ zp]
    linarith only [a]
  obtain ⟨o,c,y,e⟩ := audSplit (by omega : 5 ≤ q)
  exact div_lt_div_of_pos_left (by linarith only [c]) (by linarith only [o,c,y,e])
    (by linarith only [b,e,avbuMixed hq])

#print axioms avbuApproach
end Pairing.Work.Growth
