import ALGrowth
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n d q : ℕ}

def alCoef (d : ℕ) (a : ℝ) : ℝ := if d=1 then 1 else (d:ℝ)^(2*a)-1
def alBr (n d : ℕ) (a : ℝ) := ahPop n*alZ n d a - alX n d a*alY n a

theorem alJordan (ap : 0 < a) (hd : 1 ≤ d) :
    afJ a d ≤ alCoef d a ∧ (d=1 ∨ d.Prime → afJ a d = alCoef d a) := by
  have one : afJ a 1 = 1 := by simpa using afJSum ap (show 0<1 by decide)
  by_cases h : d=1
  · simp [h,one,alCoef]
  rw [alCoef,ite_eq_right h]
  have e := afJSum ap hd
  have v : ∑ i ∈ ({1,d} : Finset ℕ), afJ a i = 1+afJ a d := by
    rw [sum_insert (by simpa using Ne.symm h),sum_singleton,one]
  constructor
  · have sub : ({1,d} : Finset ℕ) ⊆ d.divisors :=
      insert_subset (Nat.one_mem_divisors.mpr (by omega))
        (singleton_subset_iff.mpr (Nat.mem_divisors_self d (by omega)))
    have b := sum_le_sum_of_subset_of_nonneg (f:=afJ a) sub
      (fun i hi _ => (afJPos ap (Nat.pos_of_mem_divisors hi)).le)
    linarith only [e,b,v]
  · intro u
    rw [(u.resolve_left h).divisors] at e
    linarith only [e,v]

theorem alExact (hn : 4 ≤ n) (d : ℕ) (a : ℝ) :
    ahPop n * ((n:ℝ)^a)^6 * afPart (n-1) a d = afJ a d * alBr n d a ∧
    alP n d a - alN n d a = alCoef d a * alBr n d a := by
  constructor
  · rw [mul_assoc,ahScale hn]
    have hp := ahPopPos hn
    unfold alBr alZ alY alX ahV
    field_simp
  · unfold alP alN alCoef alBr
    by_cases h : d=1
    · rw [h]; simp only [ite_true]; ring
    · simp only [h,ite_false]; ring

theorem alMinor (hn : 4 ≤ n) (hd : 1 ≤ d) (ap : 0 < a) :
    let F := ahPop n * ((n:ℝ)^a)^6 * afPart (n-1) a d
    let G := alP n d a - alN n d a
    min G 0 ≤ F ∧ (d=1 ∨ d.Prime → F=G) := by
  dsimp only
  rw [(alExact hn d a).1,(alExact hn d a).2]
  have h := alJordan ap hd
  constructor
  · rcases le_total (alBr n d a) 0 with t|t
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_right h.1 t)
    · exact (min_le_right _ _).trans (mul_nonneg (afJPos ap hd).le t)
  · intro H
    rw [h.2 H]

#print axioms alMinor
end Pairing.Work.Growth
