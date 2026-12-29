import ALForms
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

def alP (n d : ℕ) (a : ℝ) : ℝ :=
  if d=1 then ahPop n * (alZ n 1 a + ahPop n - alX n 1 a - alY n a)
  else ((d:ℝ)^(2*a)-1) * (ahPop n * (alZ n d a - alX n d a))
def alN (n d : ℕ) (a : ℝ) : ℝ :=
  if d=1 then (alX n 1 a - ahPop n) * (alY n a - ahPop n)
  else ((d:ℝ)^(2*a)-1) * (alX n d a * (alY n a - ahPop n))

theorem alRp (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a) (ab : a ≤ b) :
    alRise a b 2 (alP n d a) (alP n d b) ∧ alRise a b 2 (alN n d a) (alN n d b) := by
  have bp := ap.trans_le ab
  have mc : ahPop n = ∑ _k ∈ acPairs (n-1), (1:ℝ) := by simp [ahCard hn]
  have m : alRise a b 0 (ahPop n) (ahPop n) := by
    have t := ahPopPos hn
    exact ⟨t.le,t.le,by simp⟩
  have v : alRise a b 1 (alY n a - ahPop n) (alY n b - ahPop n) := by
    rw [alYs,alYs,mc,← sum_sub_distrib,← sum_sub_distrib]
    exact alRise.sum _ fun k _ => alSecant ap ab (alBone k)
  by_cases e : d=1
  · simp only [alP,alN,e,ite_true]
    have x : alRise a b 1 (alX n 1 a - ahPop n) (alX n 1 b - ahPop n) := by
      simp only [alXs,alMask,one_dvd,and_self,ite_true,one_mul,mc,← sum_sub_distrib]
      exact alRise.sum _ fun k _ => alSecant ap ab (alAone k)
    refine ⟨alRise.mul m (j:=2) ?_ ap bp,x.mul v ap bp⟩
    have eq (c : ℝ) : alZ n 1 c + ahPop n - alX n 1 c - alY n c =
        ∑ k ∈ acPairs (n-1), ((alA n k)^c-1)*((alB n k)^c-1) := by
      simp only [alZs,alXs,alYs,alMask,one_dvd,and_self,ite_true,one_mul,mc,
        ← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [eq,eq]
    exact alRise.sum _ fun k _ => (alSecant ap ab (alAone k)).mul
      (alSecant ap ab (alBone k)) ap bp
  · simp only [alP,alN,e,ite_false]
    have j : alRise a b 1 ((d:ℝ)^(2*a)-1) ((d:ℝ)^(2*b)-1) := by
      have t := alSecant ap ab (one_le_pow₀ (by exact_mod_cast hd : (1:ℝ) ≤ d) (n:=2))
      rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast_mul (by positivity),
        Nat.cast_ofNat] at t
      exact t
    have r (k : Fin (n-1) × Fin (n-1)) :
        alRise a b 0 (alMask d k * (alA n k)^a) (alMask d k * (alA n k)^b) := by
      have u : 0 ≤ alMask d k := by unfold alMask; split <;> norm_num
      have w : alRise a b 0 (alMask d k) (alMask d k) := ⟨u,u,by simp⟩
      exact w.mul (alBase ab (alAone k)) ap bp
    have x : alRise a b 0 (alX n d a) (alX n d b) := by
      rw [alXs,alXs]
      exact alRise.sum _ fun k _ => r k
    have y : alRise a b 1 (alZ n d a-alX n d a) (alZ n d b-alX n d b) := by
      rw [alZs,alZs,alXs,alXs,← sum_sub_distrib,← sum_sub_distrib]
      apply alRise.sum
      intro k _
      simpa only [mul_sub,mul_one] using (r k).mul (alSecant ap ab (alBone k)) ap bp
    exact ⟨j.mul (m.mul y ap bp) ap bp,j.mul (x.mul v ap bp) ap bp⟩
#print axioms alRp
end Pairing.Work.Growth
