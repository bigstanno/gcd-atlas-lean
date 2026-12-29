import ATEscape
import ADLeg
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

def auLegD (k : Fin m × Fin m) := aaDen k.1 m * aaDen k.2 m

private theorem auDirect {d t : ℕ} (hd : 0 < d) (eq : m+1=d*t) :
    aaDen (d-1) m = t := by
  rw [aaDen,Nat.sub_add_cancel hd,Nat.gcd_eq_left (show d ∣ m+1 from ⟨t,eq⟩),eq,
    show d*(d*t) = t*d^2 by ring]
  exact Nat.mul_div_cancel _ (by positivity)

private theorem auBest (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (lt : p < q) :
    let m := 2*(p*q)-1
    ∃ u v : Fin m, u ≠ v ∧ aaDen u m = 2 ∧ aaDen v m = p ∧
      ∀ i : Fin m, i ≠ u → i ≠ v → p < aaDen i m := by
  intro m
  have qp := hq.pos
  have d : 2*q < p*q := Nat.mul_lt_mul_of_pos_right (by omega) qp
  let u : Fin m := ⟨p*q-1,by unfold m; omega⟩
  let v : Fin m := ⟨2*q-1,by unfold m; omega⟩
  have uv : u ≠ v := by
    intro h
    have : p*q-1 = 2*q-1 := congrArg Fin.val h
    omega
  have hu : aaDen u m = 2 := auDirect (d:=p*q) (by omega) (by unfold m; omega)
  have hv : aaDen v m = p := auDirect (d:=2*q) (by omega) (by
    unfold m
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*(p*q))]
    ring)
  refine ⟨u,v,uv,hu,hv,?_⟩
  obtain ⟨f,inj,mem,den⟩ := adLeg hp hq pg lt.le
  have cases (i : Fin m) : f i = (2,0) ∨ p ≤ (f i).1 := by
    rcases mem_insert.mp (mem i) with h|h
    · exact Or.inl h
    right
    have h' := (mem_product.mp h).1
    simp only [adTail,mem_insert,mem_singleton] at h'
    have := Nat.le_mul_of_pos_right p qp
    omega
  have fu : f u = (2,0) := by
    rcases cases u with h|h
    · exact h
    have e := den u
    rw [hu,Nat.mul_add,Nat.mul_one] at e
    omega
  have other (i : Fin m) (ne : i ≠ u) (h : aaDen i m ≤ p) : f i = (p,0) := by
    have k := (cases i).resolve_left (fun e => ne (inj (e.trans fu.symm)))
    rw [den,Nat.mul_add,Nat.mul_one] at h
    have z : (f i).2 = 0 := by
      by_contra hn
      have := Nat.le_mul_of_pos_right (f i).1 (Nat.pos_of_ne_zero hn)
      omega
    exact Prod.ext (show (f i).1 = p by omega) z
  exact fun i iu iv => lt_of_not_ge fun h =>
    iv (inj ((other i iu h).trans (other v uv.symm hv.le).symm))

theorem auLegPair (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (lt : p < q) :
    let m := 2*(p*q)-1
    (∀ k ∈ acPairs m, 2*p ≤ auLegD k) ∧
      ((acPairs m).filter (fun k => auLegD k = 2*p)).card = 2 := by
  intro m
  obtain ⟨u,v,uv,hu,hv,other⟩ := auBest hp hq pg lt
  have aux (i : Fin m) (h : i ≠ u) : p ≤ aaDen i m ∧ (aaDen i m = p → i = v) := by
    by_cases e : i = v
    · exact ⟨by rw [e,hv],fun _ => e⟩
    exact ⟨(other i h e).le,fun eq => False.elim ((other i h e).ne eq.symm)⟩
  have cmp (i j : Fin m) (ne : i ≠ j) : 2*p ≤ aaDen i m * aaDen j m ∧
      (aaDen i m * aaDen j m = 2*p → (i=u ∧ j=v) ∨ (i=v ∧ j=u)) := by
    by_cases e : i = u
    · subst i
      rw [hu]
      obtain ⟨r,s⟩ := aux j ne.symm
      exact ⟨by omega,fun _ => Or.inl ⟨rfl,s (by omega)⟩⟩
    obtain ⟨r,s⟩ := aux i e
    by_cases b : j = u
    · subst j
      rw [hu]
      exact ⟨by omega,fun _ => Or.inr ⟨s (by omega),rfl⟩⟩
    have := (aux j b).1
    have k : 2*p < aaDen i m * aaDen j m := by nlinarith
    exact ⟨k.le,fun eq => False.elim (k.ne eq.symm)⟩
  refine ⟨fun k h => (cmp k.1 k.2 (mem_filter.mp h).2).1,?_⟩
  have eq : ((acPairs m).filter (fun k => auLegD k = 2*p)) = {(u,v),(v,u)} := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨h,eq⟩ := mem_filter.mp h
      simpa using (cmp i j (mem_filter.mp h).2).2 eq
    intro h
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [acPairs,auLegD,m,uv,hu,hv]
    · simp [acPairs,auLegD,m,uv.symm,hu,hv]
      omega
  rw [eq]
  simp [uv]
#print axioms auLegPair

end Pairing.Work.Growth
