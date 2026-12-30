import AYGap

noncomputable section
namespace Pairing.Work.Growth.Dichotomy.Tail
open Finset Board

def budget (n : ℕ) := if n.Prime then 2 else 2*n.minFac

variable {n : ℕ}

theorem two_le (hn : 4 ≤ n) : 2 ≤ budget n := by
  have := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  unfold budget
  split <;> omega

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

private theorem cheapLabels (hn : 4 ≤ n) (pers : IsPersistent n) :
    Cheap (fun i : Fin (n-1) => cost n (i.val+1)) (2*n.minFac) := by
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

private theorem costId (hn : 4 ≤ n) (i : Fin (n-1)) :
    Arrival.kernel 1 i.val (n-1) * (cost n (i.val+1) : ℝ) = 1 := by
  have eq : (cost n (i.val+1) : ℝ) * (Nat.gcd (i.val+1) n : ℝ)^2 =
      (↑(i.val+1 : ℕ) : ℝ) * ↑n := by
    suffices cost n (i.val+1) * (Nat.gcd (i.val+1) n)^2 = (i.val+1)*n by exact_mod_cast this
    rw [cost,sq,mul_mul_mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  rw [Study03.kernelValue,← Arrival.castSize,← Arrival.castSize,
    Nat.sub_add_cancel (show 1 ≤ n by omega),div_mul_eq_mul_div,mul_comm,eq,div_self (by positivity)]

theorem gap (hn : 4 ≤ n) (pers : IsPersistent n) {b : ℝ}
    (maxV : ∀ k ∈ acPairs (n-1), aeV 1 k ≤ b)
    (hit : ∃ k ∈ acPairs (n-1), aeV 1 k = b)
    {k : Fin (n-1) × Fin (n-1)} (loss : aeV 1 k < b) :
    ((budget n:ℝ)+1) * aeV 1 k ≤ budget n*b := by
  let f := fun i : Fin (n-1) => Arrival.kernel 1 i.val (n-1)
  have hf : ∀ i, 0 < f i := fun _ => Study03.kn _ _
  have hb : ∀ i j, i ≠ j → f i * f j ≤ b :=
    fun i j ne => maxV (i,j) (mem_filter.mpr ⟨mem_univ _,ne⟩)
  obtain ⟨⟨i,j⟩,hm,eq⟩ := hit
  have he : ∃ i j, i ≠ j ∧ f i * f j = b := ⟨i,j,(mem_filter.mp hm).2,eq⟩
  unfold budget
  split
  · rename_i pr
    have hc (w : Fin (n-1)) : f w * ((w.val+1 : ℕ):ℝ) = (n:ℝ)⁻¹ := by
      have h := costId hn w
      have co := Nat.coprime_of_lt_prime (Nat.succ_ne_zero w.val) (by omega : w.val+1 < n) pr
      simp only [cost,co.symm.gcd_eq_one,Nat.div_one,Nat.cast_mul,← mul_assoc] at h
      exact (eq_inv_of_mul_eq_one_left h)
    have cheap : Cheap (fun w : Fin (n-1) => w.val+1) 2 := by
      intro w
      by_cases e : w.val = 0
      · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; dsimp at this; omega, le_rfl⟩
      · exact ⟨⟨0,by omega⟩,by intro h; have := congrArg Fin.val h; dsimp at this; omega, by change 1 ≤ 2; decide⟩
    exact integerGap hf (by positivity : 0 < (n:ℝ)⁻¹) hc cheap hb he (i:=k.1) (j:=k.2) loss
  · exact integerGap hf one_pos (costId hn) (cheapLabels hn pers) hb he (i:=k.1) (j:=k.2) loss

#print axioms gap
end Pairing.Work.Growth.Dichotomy.Tail
