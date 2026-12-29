import AUCell
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

variable {d : ℕ}
def auGroup (k : Fin m × Fin m) := Nat.gcd (k.1.val+1) (k.2.val+1)

theorem auFibre (mn : m+1=n) (hd : 0 < d) :
    (∑ k ∈ (acPairs m).filter (fun k => auGroup k = d), aeW (1/3) k * aeV (1/3) k) ≤
      auB d n * (aubSum n (n/d) (2/3))^2 := by
  let S := (acPairs m).filter (fun k => auGroup k = d)
  let f (k : Fin m × Fin m) := ((k.1.val+1)/d,(k.2.val+1)/d)
  let T := Icc 1 (n/d)
  have fact (k) (h : k ∈ S) : k.1.val+1=d*(f k).1 ∧ k.2.val+1=d*(f k).2 := by
    have e : Nat.gcd (k.1.val+1) (k.2.val+1) = d := (mem_filter.mp h).2
    exact ⟨(Nat.mul_div_cancel' (e ▸ Nat.gcd_dvd_left _ _)).symm,
      (Nat.mul_div_cancel' (e ▸ Nat.gcd_dvd_right _ _)).symm⟩
  have inj : Set.InjOn f S := by
    intro k hk j hj e
    obtain ⟨g,h⟩ := fact k hk
    rw [e,← (fact j hj).1] at g
    rw [e,← (fact j hj).2] at h
    exact Prod.ext (Fin.ext (Nat.succ.inj g)) (Fin.ext (Nat.succ.inj h))
  have sub : S.image f ⊆ T ×ˢ T := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have u (i : Fin m) (x : ℕ) (h : i.val+1=d*x) : x ∈ T := by
      refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at h; omega),
        (Nat.le_div_iff_mul_le hd).mpr ?_⟩
      rw [Nat.mul_comm,← h]
      omega
    exact mem_product.mpr ⟨u _ _ (fact k hk).1,u _ _ (fact k hk).2⟩
  refine le_trans (sum_le_sum_of_injOn
    (g:=fun t : ℕ × ℕ => auB d n * auR t.1 n * auR t.2 n)
    f inj sub (fun k hk => auCell k mn (mem_filter.mp hk).2 (fact k hk).1 (fact k hk).2)
      (fun t _ _ => by unfold auB auR; positivity)) ?_
  rw [sum_product, sq]
  change (∑ i ∈ T, ∑ j ∈ T, auB d n * auR i n * auR j n) ≤
    auB d n * ((∑ i ∈ T, auR i n) * ∑ j ∈ T, auR j n)
  rw [← mul_assoc,mul_sum _ _ (auB d n),sum_mul]
  exact le_of_eq (sum_congr rfl (fun i _ => (mul_sum _ _ _).symm))

theorem auGroupCost (hp : p.Prime) (hq : q.Prime) (hn : n=2*(p*q)) (hd : 0 < d) :
    auB d n * (aubSum n (n/d) (2/3))^2 ≤
      576 * ((Nat.gcd d n : ℝ)/d)^(4/3:ℝ) := by
  have np : 0 < n := by rw [hn]; have := hp.pos; have := hq.pos; positivity
  have h : aubSum n (n/d) (2/3) ≤ 24*((n:ℝ)/d)^(1/3:ℝ) := by
    rw [hn]
    exact (aubLow hp hq _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by positivity) Nat.cast_div_le (by norm_num)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by unfold aubSum; exact sum_nonneg (fun _ _ => by positivity)) h 2)
      (by unfold auB; positivity)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (1/3:ℝ)*(↑(2:ℕ):ℝ)=2/3 by norm_num,← mul_assoc,mul_comm (auB d n),mul_assoc]
  rw [auB,← Real.mul_rpow (by positivity) (by positivity),
      show (Nat.gcd d n:ℝ)^2 / (d*n) * (n/d : ℝ) = ((Nat.gcd d n:ℝ)/d)^2 by
        rw [div_pow]; field_simp,
      ← Real.rpow_natCast_mul (by positivity),show (↑(2:ℕ):ℝ)*(2/3)=4/3 by norm_num]
  norm_num

/-- At exactly one third the observed total is bounded uniformly, even
when the smaller prime also grows. -/
theorem auCritical (hp : p.Prime) (hq : q.Prime) :
    atObs (2*(p*q)) (1/3) ≤ 18432 := by
  let n := 2*(p*q)
  have np : 0 < n := by unfold n; have := hp.pos; have := hq.pos; positivity
  have mem (k : Fin (n-1) × Fin (n-1)) (_ : k ∈ acPairs (n-1)) :
      auGroup k ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (by omega),
        (Nat.gcd_le_left _ (by omega)).trans (by omega)⟩
  unfold atObs
  rw [← sum_fiberwise_of_maps_to mem]
  calc
    _ ≤ ∑ d ∈ Icc 1 n, 576 * ((Nat.gcd d n:ℝ)/d)^(4/3:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      exact (auFibre (Nat.sub_add_cancel np) (mem_Icc.mp hd).1).trans
        (auGroupCost hp hq rfl (mem_Icc.mp hd).1)
    _ ≤ 18432 := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (aubHigh hp hq n) (by norm_num : (0:ℝ) ≤ 576)).trans
        (by norm_num)

#print axioms auFibre
#print axioms auGroupCost
#print axioms auCritical

end Pairing.Work.Growth
