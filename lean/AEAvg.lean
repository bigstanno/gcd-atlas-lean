import AEBase
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1600000
variable {m : ℕ} {ι : Type}

theorem aeSum (f : Fin m → Fin m → ℝ) :
    ∑ k ∈ acPairs m, f k.1 k.2 = Study03.total f := by
  rw [acPairs,sum_filter,Fintype.sum_prod_type]
  simp only [Study03.total, Study03.off, ite_not]

theorem aeCard (m : ℕ) : ((acPairs m).card:ℝ) = (m:ℝ)*(m-1) := by
  simpa using (aeSum (m:=m) (fun _ _ => 1)).trans Study03.constantTotal

theorem aePop (hm : 2 ≤ m) : 0 < (m:ℝ)*(m-1) := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact mul_pos (by linarith) (by linarith)

theorem aeNE (hm : 2 ≤ m) : (acPairs m).Nonempty := by
  have h := aePop hm
  rw [← aeCard] at h
  exact card_pos.mp (Nat.cast_pos.mp h)

theorem aeTotal (f : Fin m → Fin m → ℝ) :
    aeAvg (acPairs m) (fun k => f k.1 k.2) = Study03.total f / ((m:ℝ)*(m-1)) := by
  rw [aeAvg,aeCard,aeSum]

theorem aeLeft (hm : 2 ≤ m) (f : Fin m → ℝ) :
    aeAvg (acPairs m) (fun k => f k.1) = (∑ i, f i) / m := by
  have eq (i j : Fin m) :
      Study03.off (fun i _ => f i) i j = f i - (if i=j then f i else 0) := by
    by_cases h : i=j <;> simp [Study03.off,h]
  rw [aeTotal (fun i _ => f i)]
  simp only [Study03.total,eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq,mem_univ,ite_true,← mul_sum]
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ)-1 := by linarith
  field_simp

theorem aeRight (hm : 2 ≤ m) (f : Fin m → ℝ) :
    aeAvg (acPairs m) (fun k => f k.2) = (∑ i, f i) / m := by
  rw [← aeLeft hm f, aeTotal (fun _ j => f j), aeTotal (fun i _ => f i)]
  unfold Study03.total
  rw [sum_comm]
  simp only [Study03.off, @eq_comm (Fin m)]

theorem aeShift {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ) (u v : ℝ) :
    aeCov s (fun i => f i + u) (fun i => g i + v) = aeCov s f g := by
  have eq (i : ι) : (f i + u)*(g i + v) = f i*g i + v*f i + u*g i + u*v := by ring
  simp only [aeCov,eq,aeAdd,aeScale,aeConst hs]
  ring

theorem aeCovScale (s : Finset ι) (f g : ι → ℝ) (u v : ℝ) :
    aeCov s (fun i => u*f i) (fun i => v*g i) = u*v*aeCov s f g := by
  have eq (i : ι) : u*f i*(v*g i) = u*v*(f i*g i) := by ring
  simp only [aeCov,eq,aeScale]
  ring

end Pairing.Work.Growth
