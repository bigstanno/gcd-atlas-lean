import AYTailTwo
import AYAnalytic
import AYPrime

noncomputable section
namespace Pairing.Work.Growth.Dichotomy.Two
open Finset Real Board
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {n : ℕ}

-- Local versions of the private cost facts from AYCost for the absolute normalization.
private theorem commonFactor {i u v t : ℕ} (hn : 4 ≤ n) (_tp : 0 < t)
    (ei : i = u*t) (en : n = v*t) : cost n i ≤ u*v := by
  have d : t ∣ Nat.gcd i n :=
    Nat.dvd_gcd ⟨u,by rw [mul_comm,ei]⟩ ⟨v,by rw [mul_comm,en]⟩
  have gp := Nat.gcd_pos_of_pos_right i (by omega : 0 < n)
  have le := Nat.le_of_dvd gp d
  unfold cost
  apply Nat.mul_le_mul
  · apply Nat.le_of_mul_le_mul_right _ gp
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    exact ei.le.trans (Nat.mul_le_mul_left _ le)
  · apply Nat.le_of_mul_le_mul_right _ gp
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact en.le.trans (Nat.mul_le_mul_left _ le)

theorem twoCheap (hn : 4 ≤ n) (pers : IsPersistent n) :
    Tail.Cheap (fun i : Fin (n-1) => cost n (i.val+1)) (2*n.minFac) := by
  let p := n.minFac
  let t := n / p
  have pd : p ∣ n := Nat.minFac_dvd n
  have pp : 2 ≤ p := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have top : n = p*t := (Nat.mul_div_cancel' pd).symm
  have tp : 0 < t := Nat.div_pos (Nat.le_of_dvd (by omega) pd) (by omega)
  have lt : t < n := Nat.div_lt_self (by omega) (by omega)
  intro i
  by_cases h : i.val+1 = t
  · rcases pers with ⟨even,⟨j,ej⟩,_⟩|⟨odd,_⟩
    · have pe : p = 2 := (Nat.minFac_eq_two_iff n).mpr even
      rw [pe] at top
      refine ⟨⟨j-1,by omega⟩,by intro he; have := congrArg Fin.val he; dsimp at this; omega,?_⟩
      change cost n (j-1+1) ≤ 2*p
      rw [pe]
      exact commonFactor (n:=n) (t:=j) (u:=1) (v:=4) hn (by omega) (by omega) (by omega)
    · have po : p ≠ 2 := mt (Nat.minFac_eq_two_iff n).mp odd
      have lt2 : 2*t < n := (Nat.mul_lt_mul_of_pos_right (by omega : 2 < p) tp).trans_eq top.symm
      refine ⟨⟨2*t-1,by omega⟩,by intro he; have := congrArg Fin.val he; dsimp at this; omega,?_⟩
      exact commonFactor (u:=2) hn tp (by dsimp; omega) top
  · refine ⟨⟨t-1,by omega⟩,by intro he; have := congrArg Fin.val he; dsimp at this; omega,?_⟩
    exact (commonFactor (u:=1) hn tp (by dsimp; omega) top).trans (by dsimp [p]; omega)

theorem costId (hn : 4 ≤ n) (i : Fin (n-1)) :
    Arrival.kernel 1 i.val (n-1) * (cost n (i.val+1) : ℝ) = 1 := by
  have eq : (cost n (i.val+1) : ℝ) * (Nat.gcd (i.val+1) n : ℝ)^2 =
      (↑(i.val+1 : ℕ) : ℝ) * ↑n := by
    suffices cost n (i.val+1) * (Nat.gcd (i.val+1) n)^2 = (i.val+1)*n by exact_mod_cast this
    rw [cost,sq,mul_mul_mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,
    Nat.sub_add_cancel (show 1 ≤ n by omega),div_mul_eq_mul_div,mul_comm,eq,div_self (by positivity)]


def first (n : ℕ) := n/n.minFac
def den (n i : ℕ) := n / Nat.gcd i n
def num (n i : ℕ) := i / Nat.gcd i n
def weight (p d : ℕ) : ℝ := (2*(p : ℝ)/(d:ℝ))^2
def part (n i : ℕ) : ℝ := if i = first n then 0 else weight n.minFac (cost n i)
def mass (n : ℕ) : ℝ := ∑ i : Fin (n-1), part n (i.val+1)

theorem firstFacts (hn : 4 ≤ n) :
    0 < first n ∧ first n < n ∧ cost n (first n) = n.minFac := by
  have pp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have pd := Nat.minFac_dvd n
  have tp : 0 < first n := Nat.div_pos (Nat.le_of_dvd (by omega) pd) (by omega)
  have top : n.minFac * first n = n := Nat.mul_div_cancel' pd
  have d : first n ∣ n := ⟨n.minFac, by rw [mul_comm,top]⟩
  refine ⟨tp,Nat.div_lt_self (by omega) pp,?_⟩
  rw [cost,Nat.gcd_eq_left d,Nat.div_self tp,one_mul]
  exact Nat.eq_of_mul_eq_mul_right tp ((Nat.div_mul_cancel d).trans top.symm)

theorem strip {i : ℕ} (hi : 0 < i) (lt : i < n) :
    0 < num n i ∧ num n i < den n i ∧ den n i ∣ n ∧ den n i ≤ n ∧
    num n i * Nat.gcd i n = i ∧ den n i * Nat.gcd i n = n := by
  have di := Nat.gcd_dvd_left i n
  have dn := Nat.gcd_dvd_right i n
  have dp := Nat.pos_of_dvd_of_pos di hi
  have e := Nat.div_mul_cancel di
  have f := Nat.div_mul_cancel dn
  exact ⟨Nat.div_pos (Nat.le_of_dvd hi di) dp,
    Nat.lt_of_mul_lt_mul_right (by unfold num den; rw [e,f]; exact lt),
    Nat.div_dvd_of_dvd dn,Nat.div_le_self _ _,e,f⟩

theorem primeGap {q : ℕ} (hn : 4 ≤ n) (h : IsPersistent n) (pq : q.Prime) (qd : q ∣ n)
    (ne : q ≠ n.minFac) : 2*n.minFac+1 ≤ q := by
  have lo := Nat.minFac_le_of_dvd pq.two_le qd
  rcases h with ⟨even,_,no3⟩ | ⟨odd,rule⟩
  · have := (Nat.minFac_eq_two_iff n).mpr even
    have q3 : q ≠ 3 := by rintro rfl; exact no3 qd
    have := pq.eq_two_or_odd
    omega
  · have b := rule q pq qd
    have np := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    have po : n.minFac ≠ 2 := mt (Nat.minFac_eq_two_iff n).mp odd
    have le : 2*n.minFac ≤ q := by
      by_contra! hh
      exact b ⟨lt_of_le_of_ne lo ne.symm,hh⟩
    by_contra! hh
    have eq : q = 2*n.minFac := by omega
    rcases pq.eq_one_or_self_of_dvd 2 ⟨n.minFac,eq⟩ with a|a
    · omega
    · omega

theorem restCost (hn : 4 ≤ n) (h : IsPersistent n) {i : ℕ}
    (hi : 0 < i) (lt : i < n) (ne : i ≠ first n) : 2*n.minFac ≤ cost n i := by
  obtain ⟨k,kr,rd,_,e,f⟩ := strip hi lt
  have p := Nat.minFac_le_of_dvd (show 2 ≤ den n i by omega) rd
  change 2*n.minFac ≤ num n i * den n i
  by_cases a : num n i = 1
  · rw [a,one_mul] at e ⊢
    have pp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    have md := Nat.minFac_dvd (den n i)
    have mp := Nat.minFac_prime (show den n i ≠ 1 by omega)
    by_cases z : (den n i).minFac = n.minFac
    · rw [z] at md
      obtain ⟨u,hu⟩ := md
      have up : 2 ≤ u := by
        by_contra! tiny
        interval_cases u
        · simp at hu; omega
        · rw [mul_one] at hu
          rw [hu,e] at f
          exact ne (Nat.eq_of_mul_eq_mul_left (by omega) (f.trans (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm))
      rw [hu,mul_comm]
      exact Nat.mul_le_mul_left _ up
    · exact (Nat.le_of_succ_le (primeGap hn h mp (dvd_trans md rd) z)).trans
        (Nat.le_of_dvd (by omega) md)
  · exact Nat.mul_le_mul (by omega) p

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := by
  apply sum_nonneg
  intro i _
  unfold part weight
  split <;> positivity

theorem mass_eq (hn : 4 ≤ n) :
    mass n + 4 = ∑ i : Fin (n-1), weight n.minFac (cost n (i.val+1)) := by
  obtain ⟨hp,lt,eq⟩ := firstFacts hn
  let t : Fin (n-1) := ⟨first n-1,by omega⟩
  have e : t.val+1 = first n := Nat.sub_add_cancel hp
  have pp : (n.minFac:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.minFac_pos n)
  have id : (∑ i : Fin (n-1), if i = t then (4:ℝ) else 0) = 4 := by simp
  unfold mass
  rw [← id,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i = t
  · subst i
    simp only [e,part,eq,ite_true,zero_add,weight]
    field_simp
    ring
  · have ne : i.val+1 ≠ first n := fun w => h (Fin.ext (by omega))
    simp [part,ne,h]

theorem finiteMass (hn : 14 ≤ n) (hu : n < 128) (h : IsPersistent n) :
    8 * mass n + (mass n)^2 < 2*((n:ℝ)-2) := by
  let f (j : ℕ) :=
    let b := cost n (j+1)^2
    if j+1 = first n then 0 else (4096*n.minFac^2+b-1)/b
  have eq : units n = ∑ j ∈ range (n-1), f j := by
    rw [← List.toFinset_range, List.sum_toFinset f List.nodup_range]
    rfl
  have le : 1024 * mass n ≤ (units n:ℝ) := by
    rw [eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun j => (f j:ℝ)),mass,mul_sum]
    refine sum_le_sum fun j _ => ?_
    have pos : 0 < cost n (j.val+1) := by
      obtain ⟨a,b,_⟩ := strip (Nat.succ_pos j.val) (show j.val+1<n by omega)
      exact Nat.mul_pos a (a.trans b)
    by_cases ne : j.val+1 = first n
    · simp [part,f,ne]
    simp only [f,part,ne,ite_false,weight]
    have hc := ceilUnit n.minFac (cost n (j.val+1)^2) (by positivity)
    have cp : 0 < (cost n (j.val+1):ℝ) := by exact_mod_cast pos
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    convert (show (4096:ℝ)*n.minFac^2 ≤
      (↑((4096*n.minFac^2+cost n (j.val+1)^2-1)/cost n (j.val+1)^2 : ℕ):ℝ) *
        (cost n (j.val+1):ℝ)^2 by exact_mod_cast hc) using 1
    ring
  have hq := finite hn hu h
  have r : (8:ℝ)*1024*units n+(units n:ℝ)^2 < 2*((n:ℝ)-2)*1024^2 := by
    have w := Nat.cast_lt (α:=ℝ) |>.mpr hq
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at w
    norm_num at w ⊢
    exact w
  nlinarith [pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 1024) (mass_nonneg n)) le 2]

end Pairing.Work.Growth.Dichotomy.Two
