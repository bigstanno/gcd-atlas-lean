import AYTwoBase

noncomputable section
namespace Pairing.Work.Growth.Dichotomy.Two
open Finset Real Board
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {n : ℕ}

def z (j : ℕ) : ℝ := 1 / (j:ℝ)^2

theorem tailZ (s : Finset ℕ) (q : ℕ) (hq : 2 ≤ q) (lo : ∀ j ∈ s, q ≤ j) :
    ∑ j ∈ s, z j ≤ 1/((q:ℝ)-1) := by
  let t := q + s.sup id + 1
  let f (i : ℕ) := 1/((i:ℝ)-1)
  have tq : q ≤ t := by unfold t; omega
  have sub : s ⊆ Ico q t := by
    intro j hj
    have lb : j ≤ s.sup id := le_sup (f:=id) hj
    exact mem_Ico.mpr ⟨lo j hj,by unfold t; omega⟩
  have tel (v : ℕ) : ∑ j ∈ range v, (f j - f (j+1)) = f 0 - f v := by
    induction v with
    | zero => simp
    | succ i ih => rw [sum_range_succ,ih]; ring
  calc
    _ ≤ ∑ j ∈ Ico q t, z j := sum_le_sum_of_subset_of_nonneg sub (by intros; unfold z; positivity)
    _ ≤ ∑ j ∈ Ico q t, (f j - f (j+1)) := by
      refine sum_le_sum fun j hj => ?_
      have hj2 : (2:ℝ) ≤ j := by exact_mod_cast hq.trans (mem_Ico.mp hj).1
      have jp : 0 < (j:ℝ)-1 := by linarith
      have jp' : 0 < (j:ℝ) := by linarith
      simp only [z,f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      nlinarith
    _ = f q - f t := by rw [sum_Ico_eq_sub _ tq,tel,tel]; ring
    _ ≤ _ := sub_le_self _ (by
      have : (2:ℝ) ≤ t := by exact_mod_cast hq.trans tq
      unfold f; exact div_nonneg zero_le_one (by linarith))

theorem zeta (s : Finset ℕ) (_pos : ∀ j ∈ s, 0 < j) :
    ∑ j ∈ s, z j ≤ 5/3 := by
  have cut : (∑ j ∈ s with j < 6, z j) ≤ ∑ j ∈ range 6, z j := by
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
      (by intros; unfold z; positivity)
  have six : (∑ j ∈ range 6, z j) = 5269/3600 := by norm_num [z, sum_range_succ]
  have rest := tailZ (s.filter fun j => ¬ j < 6) 6 (by decide)
    (fun j hj => le_of_not_gt (mem_filter.mp hj).2)
  norm_num at rest
  rw [← sum_filter_add_sum_filter_not s (fun j => j < 6) z]
  simp only [not_lt]
  linarith

theorem fullWeight (hn : 4 ≤ n) :
    mass n + 4 ≤ (∑ d ∈ n.divisors.erase 1, weight n.minFac d) * (5/3) := by
  let d (i : Fin (n-1)) := den n (i.val+1)
  let k (i : Fin (n-1)) := num n (i.val+1)
  let f (i : Fin (n-1)) := weight n.minFac (cost n (i.val+1))
  have maps (i) (_ : i ∈ (univ : Finset (Fin (n-1)))) : d i ∈ n.divisors.erase 1 := by
    obtain ⟨a,b,c,_⟩ := strip (Nat.succ_pos i.val) (show i.val+1<n by omega)
    exact mem_erase.mpr ⟨(lt_of_le_of_lt (show 1 ≤ _ from a) b).ne',Nat.mem_divisors.mpr ⟨c,by omega⟩⟩
  rw [mass_eq hn]
  change ∑ i, f i ≤ _
  rw [← sum_fiberwise_of_maps_to maps f,sum_mul]
  refine sum_le_sum fun r hr => ?_
  let s := univ.filter fun i => d i = r
  have inj : Set.InjOn k ↑s := by
    intro i hi j hj ke
    have d1 : d i = r := (mem_filter.mp hi).2
    have d2 : d j = r := (mem_filter.mp hj).2
    obtain ⟨a,b,_,_,e,g⟩ := strip (Nat.succ_pos i.val) (show i.val+1<n by omega)
    obtain ⟨_,_,_,_,e',g'⟩ := strip (Nat.succ_pos j.val) (show j.val+1<n by omega)
    change d i * _ = n at g
    change d j * _ = n at g'
    rw [d1] at g
    rw [d2] at g'
    have rp : 0 < r := by rw [← d1]; exact a.trans b
    have gg := Nat.eq_of_mul_eq_mul_left rp (g.trans g'.symm)
    change k i * _ = _ at e
    rw [ke, gg] at e
    exact Fin.ext (Nat.succ.inj (e.symm.trans e'))
  have pos : ∀ j ∈ s.image k, 0 < j := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact (strip (Nat.succ_pos i.val) (show i.val+1<n by omega)).1
  calc
    _ = ∑ i ∈ s, weight n.minFac r * z (k i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [← (show d i = r from (mem_filter.mp hi).2)]
      change weight _ (k i * d i) = _
      simp only [weight,z,Nat.cast_mul,mul_pow,div_eq_mul_inv,mul_inv_rev]
      ring
    _ = weight n.minFac r * ∑ j ∈ s.image k, z j := by rw [sum_image inj,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (zeta _ pos) (sq_nonneg _)

theorem grouped (hn : 4 ≤ n) (h : IsPersistent n) :
    ∑ d ∈ n.divisors.erase 1, weight n.minFac d ≤
      20/3 + ((n.primeFactors.card:ℝ)-1) := by
  let p := n.minFac
  have pp : 2 ≤ p := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have pd : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd n,by omega⟩
  let D := n.divisors.erase 1
  have dv (d) (hd : d ∈ D) := (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
  have maps (d) (hd : d ∈ D) : d.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (mem_erase.mp hd).1,
      dvd_trans (Nat.minFac_dvd _) (dv d hd),by omega⟩
  have W : (∑ q ∈ n.primeFactors, (if q = p then (20:ℝ)/3 else 1)) =
      20/3 + ((n.primeFactors.card:ℝ)-1) := by
    rw [← add_sum_erase _ _ pd,ite_eq_left rfl]
    have e : ∀ q ∈ n.primeFactors.erase p, (if q = p then (20:ℝ)/3 else 1) = 1 :=
      fun q hq => ite_eq_right (mem_erase.mp hq).1
    rw [sum_congr rfl e, sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem pd,
      Nat.cast_sub (card_pos.mpr ⟨p,pd⟩),Nat.cast_one]
  rw [← W,← sum_fiberwise_of_maps_to maps (weight n.minFac)]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,qd,_⟩ := Nat.mem_primeFactors.mp hq
  let s := D.filter fun d => d.minFac = q
  let u (d : ℕ) := d/q
  have qu (d) (hd : d ∈ s) : q * u d = d := by
    have e := (mem_filter.mp hd).2
    exact Nat.mul_div_cancel' (e ▸ Nat.minFac_dvd d)
  have inj : Set.InjOn u ↑s := fun i hi j hj eq => (qu i hi).symm.trans
    ((congrArg (q * ·) eq).trans (qu j hj))
  have pos (v) (hv : v ∈ s.image u) : 0 < v := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    have dp := Nat.pos_of_dvd_of_pos (dv _ (mem_filter.mp hd).1) (by omega : 0 < n)
    have dd := qu d hd
    by_contra! bad
    rw [show u d = 0 by omega,mul_zero] at dd
    omega
  have eq : ∑ d ∈ s, weight p d = weight p q * ∑ v ∈ s.image u, z v := by
    rw [sum_image inj,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    conv => lhs; rw [← qu d hd]
    simp only [weight,z,Nat.cast_mul,mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  change (∑ d ∈ s, weight p d) ≤ _
  rw [eq]
  split
  · rename_i same
    have wp : weight p q = 4 := by
      rw [same,weight]
      have : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
      field_simp
      ring
    rw [wp]
    linarith [zeta _ pos]
  · rename_i ne
    have tail := tailZ ((s.image u).erase 1) q pr.two_le (by
      intro v hv
      obtain ⟨nv,iv⟩ := mem_erase.mp hv
      have vp := pos v iv
      obtain ⟨d,hd,rfl⟩ := mem_image.mp iv
      rw [← (mem_filter.mp hd).2]
      apply Nat.minFac_le_of_dvd (by omega : 2 ≤ u d)
      exact ⟨q,by rw [mul_comm,qu d hd]⟩)
    have val : ∑ v ∈ s.image u, z v ≤ 1+1/((q:ℝ)-1) := by
      by_cases e : 1 ∈ s.image u
      · rw [← add_sum_erase _ _ e,show z 1 = 1 by norm_num [z]]
        exact add_le_add le_rfl tail
      · rw [erase_eq_of_notMem e] at tail
        linarith
    apply (mul_le_mul_of_nonneg_left val (sq_nonneg _ : 0 ≤ weight p q)).trans
    have qp : (2:ℝ) ≤ q := by exact_mod_cast pr.two_le
    have pp' : (2:ℝ) ≤ p := by exact_mod_cast pp
    have cp : 0 < (q:ℝ)-1 := by linarith
    have zq : 0 < (q:ℝ) := by linarith
    have w := block pp' (show 2*(p:ℝ)+1 ≤ q by exact_mod_cast primeGap hn h pr qd ne)
    rw [div_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right w zq.le]

theorem countSize (hn : 128 ≤ n) (h : IsPersistent n) :
    128*2^(n.primeFactors.card-4) ≤ n := by
  by_cases small : n.primeFactors.card ≤ 4
  · simpa [Nat.sub_eq_zero_of_le small] using hn
  let p := n.minFac
  have pr := Nat.minFac_prime (show n ≠ 1 by omega)
  have pp : 2 ≤ p := pr.two_le
  have mem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.minFac_dvd n,by omega⟩
  let k := n.primeFactors.card-4
  have card : (n.primeFactors.erase p).card = k+3 := by
    rw [card_erase_of_mem mem]; unfold k; omega
  have lower : ∀ q ∈ n.primeFactors.erase p, 5 ≤ q := by
    intro q hq
    obtain ⟨ne,m⟩ := mem_erase.mp hq
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp m
    exact (show 5 ≤ 2*p+1 by omega).trans (primeGap (by omega) h prime dv ne)
  calc
    128*2^k ≤ 2*(5^k*5^3) := by
      have v : (2:ℕ)^k ≤ 5^k := Nat.pow_le_pow_left (by decide) k
      omega
    _ = 2*(∏ _q ∈ n.primeFactors.erase p, (5:ℕ)) := by rw [prod_const,card,pow_add]
    _ ≤ p*(∏ q ∈ n.primeFactors.erase p, q) := Nat.mul_le_mul pp (prod_le_prod lower)
    _ = ∏ q ∈ n.primeFactors, q := mul_prod_erase _ (fun q : ℕ => q) mem
    _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)

theorem massTest (hn : 14 ≤ n) (h : IsPersistent n) :
    8 * mass n + (mass n)^2 < 2*((n:ℝ)-2) := by
  by_cases hu : n < 128
  · exact finiteMass hn hu h
  have big := le_of_not_gt hu
  let k := n.primeFactors.card-4
  have scale : (109+15*(k:ℝ))^2+72*(109+15*(k:ℝ))+324 < 162*(n:ℝ) := by
    have w : (109+15*k)^2+72*(109+15*k)+324 < 162*n := by
      apply (scalar k).trans_le
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 162 (countSize big h)
    exact_mod_cast w
  have card : (n.primeFactors.card:ℝ) ≤ k+4 := by
    exact_mod_cast (show n.primeFactors.card ≤ k+4 by unfold k; omega)
  have s : 9*mass n ≤ 109+15*(k:ℝ) := by
    linarith [fullWeight (show 4 ≤ n by omega),grouped (by omega) h]
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (mass_nonneg n)) s 2
  nlinarith

#print axioms massTest
end Pairing.Work.Growth.Dichotomy.Two
