import AVSLegs
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

def avsPair (p : ℕ) (k : Fin m × Fin m) := (↑(2*p:ℕ):ℝ) / (auLegD k:ℝ)

theorem avsVsum (p q : ℕ) (a : ℝ) :
    auV p q a = ∑ i ∈ acPairs (2*(p*q)-1), avsPair p i ^ a := by
  rw [auV,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [auLegDen, ← Real.mul_rpow (by positivity) (by positivity),mul_comm,avsPair,
    div_eq_mul_inv]

theorem avsVmass (hp : p.Prime) (hq : q.Prime) :
    ∑ i ∈ acPairs (2*(p*q)-1), avsPair p i ≤ 512 * (p:ℝ) := by
  have h := avsVsum p q 1
  simp only [Real.rpow_one,auV] at h
  rw [← h]
  have t := mul_le_mul_of_nonneg_right (auMass hp hq).1
    (show (0:ℝ) ≤ (↑(2*p:ℕ):ℝ) by positivity)
  push_cast at t ⊢
  linarith only [t]

/-- The two ordered leading pairs are followed by four at half their weight. -/
theorem avsV (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (far : 3*p ≤ q)
    (ha : 1 ≤ a) :
    1 + 2*((1:ℝ)/2)^a ≤ auV p q a / 2 ∧
    auV p q a / 2 ≤ 1 + 2*((1:ℝ)/2)^a + 576*(p:ℝ)*((4:ℝ)/9)^a := by
  let m := 2*(p*q)-1
  let s := acPairs m
  obtain ⟨u,v,x,y,hu,hv,hx,hy,xy,other⟩ := avsLegs hp hq pg far
  change aaDen u m = 2 at hu
  change aaDen v m = p at hv
  change aaDen x m = 2*p at hx
  change aaDen y m = 2*p at hy
  change ∀ i : Fin m, i ≠ u → i ≠ v → i ≠ x → i ≠ y → 3*p ≤ aaDen i m at other
  have uv : u ≠ v := fun h => by rw [h,hv] at hu; omega
  have ux : u ≠ x := fun h => by rw [h,hx] at hu; omega
  have uy : u ≠ y := fun h => by rw [h,hy] at hu; omega
  have vx : v ≠ x := fun h => by rw [h,hx] at hv; omega
  have vy : v ≠ y := fun h => by rw [h,hy] at hv; omega
  let t : Finset (Fin m × Fin m) := {(u,v),(v,u),(u,x),(x,u),(u,y),(y,u)}
  have sub : t ⊆ s := by
    intro k hk
    simp only [t,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [s,acPairs,uv,ux,uy,uv.symm,ux.symm,uy.symm]
  have lower (i : Fin m) (h : i ≠ u) :
      p ≤ aaDen i m ∧ (i ≠ v → 2*p ≤ aaDen i m) := by
    by_cases l : i = v
    · subst i; simp [hv]
    by_cases r : i = x
    · subst i; omega
    by_cases z : i = y
    · subst i; omega
    have := other i h l r z
    omega
  have d (i j : Fin m) (e : (i,j) ∈ s \ t) : 6*p ≤ auLegD (i,j) := by
    obtain ⟨h,ne⟩ := mem_sdiff.mp e
    have ij : i ≠ j := (mem_filter.mp h).2
    simp only [t,mem_insert,mem_singleton,Prod.mk.injEq] at ne
    change 6*p ≤ aaDen i m * aaDen j m
    by_cases a : i = u
    · subst i
      rw [hu]
      push Not at ne
      have := other j ij.symm (by tauto) (by tauto) (by tauto)
      omega
    by_cases b : j = u
    · subst j
      rw [hu]
      push Not at ne
      have := other i a (by tauto) (by tauto) (by tauto)
      omega
    have base : 6*p ≤ p*(2*p) := by nlinarith
    by_cases c : j = v
    · subst j
      rw [hv,mul_comm (aaDen i m)]
      exact base.trans (Nat.mul_le_mul_left _ ((lower i a).2 ij))
    exact base.trans (Nat.mul_le_mul (lower i a).1 ((lower j b).2 c))
  have gap (k) (h : k ∈ s \ t) : avsPair p k ≤ 4/9 := by
    have h' : 6*p ≤ auLegD k := d k.1 k.2 h
    have pos : 0 < (auLegD k:ℝ) := by exact_mod_cast (show 0 < auLegD k by omega)
    rw [avsPair,div_le_div_iff₀ pos (by norm_num)]
    exact_mod_cast (show 2*p*9 ≤ 4*auLegD k by omega)
  have c : ∑ i ∈ t, avsPair p i ^ a = 2 + 4*((1:ℝ)/2)^a := by
    have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have r : (2:ℝ)*p/(2*(2*p)) = 1/2 := by field_simp
    have l : (2:ℝ)*p/(2*p*2) = 1/2 := by field_simp
    have z : (2:ℝ)*p/(p*2) = 1 := by field_simp
    simp [t,uv,ux,uy,vx,vy,xy,uv.symm,ux.symm,uy.symm,
      avsPair,auLegD,hu,hv,hx,hy,r,l,z,div_self (by positivity : (2:ℝ)*p ≠ 0)]
    ring
  obtain ⟨l,h⟩ := avsTail sdiff_subset (fun i _ => by unfold avsPair; positivity)
    (avsVmass hp hq) gap ha
  rw [avsVsum,← sum_sdiff sub,c]
  constructor <;> linarith only [l,h]

#print axioms avsVsum
#print axioms avsVmass
#print axioms avsV
end Pairing.Work.Growth
