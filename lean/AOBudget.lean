import AOTail
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

variable {k : ℕ} {K : Finset ℕ}

/-- Count-only budget in the n^(4a) normalization of anBySize. -/
def aoBudget (n : ℕ) (a : ℝ) := anBudget n a (fun _ => 1) (anCap n)
def aoEnd (n d : ℕ) := (n-1)/((n-1)/d)
def aoCost (n d : ℕ) (a : ℝ) := anPrice n ((n-1)/d) 1 (aoEnd n d) a
def aoWins (n : ℕ) (a : ℝ) (K : Finset ℕ) :=
  aoBudget n a < ((n:ℝ)^a)^4 * ahNet n a K

theorem aoFlat (n : ℕ) (a : ℝ) :
    aoBudget n a = ((n:ℝ)^a)^4 * max (-afPart (n-1) a 1) 0 +
      ∑ d ∈ Icc 2 (n-1), aoCost n d a := by
  unfold aoBudget anBudget
  congr 1
  let f := anKey n (fun _ => 1)
  let h (j : ℕ × ℕ) := anPrice n j.1 j.2 (anCap n j) a
  have eq := sum_fiberwise_of_maps_to' (s:=Icc 2 (n-1)) (g:=f)
    (t:=(Icc 2 (n-1)).image f) (fun i hi => mem_image_of_mem _ hi) h
  simp only [sum_const,nsmul_eq_mul] at eq
  exact eq

theorem aoDominates (hn : 4 ≤ n) (ap : 0 < a) (h : aoWins n a K) : ahDom n a K :=
  lt_of_mul_lt_mul_left ((anBySize hn ap).trans_lt h) (by positivity)

theorem aoEndLe (hd : d ∈ Icc 2 (n-1)) : d ≤ aoEnd n d := by
  obtain ⟨l,u⟩ := mem_Icc.mp hd
  apply (Nat.le_div_iff_mul_le (Nat.div_pos u (by omega))).mpr
  rw [mul_comm]
  exact Nat.div_mul_le_self _ _

theorem aoExactEnd (hd : 1 ≤ d) (dk : d ≤ k) (hk : k*(k+1) ≤ n-1) :
    aoEnd n d = d := by
  let m := n-1
  have sq : d*(d+1) ≤ m :=
    (Nat.mul_le_mul dk (Nat.succ_le_succ dk)).trans hk
  have u : d+1 ≤ m/d := (Nat.le_div_iff_mul_le hd).mpr ((mul_comm _ _).le.trans sq)
  have rp : 0 < m/d := by omega
  change m/(m/d) = d
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul rp]
    have t := Nat.lt_mul_div_succ m hd
    nlinarith
  · exact (Nat.le_div_iff_mul_le rp).mpr (Nat.mul_div_le m d)

theorem aoZero (hd : 1 ≤ d) (dk : d ≤ k) (hk : k*(k+1) ≤ n-1)
    (good : 0 < anGain n ((n-1)/d) 1 d a) : aoCost n d a = 0 := by
  rw [aoCost,aoExactEnd hd dk hk,anPrice,max_eq_right (neg_nonpos.mpr good.le),mul_zero]

/-- To certify every block containing 1, reserve one full budget for
losses already inside the block and one for the right side. -/
theorem aoCover (hn : 4 ≤ n) (ap : 0 < a) (ks : K ⊆ Icc 1 (n-1)) (one : 1 ∈ K)
    (win : 2 * aoBudget n a < ((n:ℝ)^a)^4 * afPart (n-1) a 1) : aoWins n a K := by
  have loss : -ahNet n a (K.erase 1) ≤ ahLoss n a := by
    rw [ahNet,← sum_neg_distrib]
    exact (sum_le_sum (s:=K.erase 1) (fun d _ => le_max_left (-afPart (n-1) a d) 0)).trans
      (sum_le_sum_of_subset_of_nonneg ((K.erase_subset 1).trans ks) fun _ _ _ => le_max_right _ _)
  have fee : ((n:ℝ)^a)^4 * -ahNet n a (K.erase 1) ≤ aoBudget n a :=
    (mul_le_mul_of_nonneg_left loss (by positivity)).trans (anBySize hn ap)
  have eq : ahNet n a K = afPart (n-1) a 1 + ahNet n a (K.erase 1) :=
    (add_sum_erase _ _ one).symm
  rw [aoWins,eq]
  linarith only [win,fee]

#print axioms aoFlat
#print axioms aoCover
end Pairing.Work.Growth
