import Study11
open Filter Set
noncomputable section
namespace Atlas
abbrev Pair := ℕ × ℕ
def prim (p : Pair) := Nat.gcd (p.1+1) (p.2+1) = 1
abbrev P := {p : Pair // prim p}
def dil (d i : ℕ) := (d+1)*(i+1)-1
@[simp] lemma dil_succ (d i : ℕ) : dil d i + 1 = (d+1)*(i+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
def scale (d : ℕ) (p : Pair) : Pair := (dil d p.1,dil d p.2)

def splitPair : P × ℕ ≃ Pair := by
  apply Equiv.ofBijective (fun q => scale q.2 q.1.val)
  constructor
  · rintro ⟨⟨⟨a,b⟩,hp⟩,d⟩ ⟨⟨⟨c,e⟩,hq⟩,k⟩ eq
    change Nat.gcd (a+1) (b+1) = 1 at hp
    change Nat.gcd (c+1) (e+1) = 1 at hq
    have h := congrArg (fun p : Pair => Nat.gcd (p.1+1) (p.2+1)) eq
    simp [scale,Nat.gcd_mul_left,hp,hq] at h
    subst k
    have ha := congrArg (fun p : Pair => p.1+1) eq
    have hb := congrArg (fun p : Pair => p.2+1) eq
    simp [scale] at ha hb
    simp [ha,hb]
  · rintro ⟨a,b⟩
    let d := Nat.gcd (a+1) (b+1)
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have ha : (a+1)/d - 1 + 1 = (a+1)/d :=
      Nat.sub_add_cancel (Nat.div_pos (Nat.gcd_le_left _ (by omega)) hd)
    have hb : (b+1)/d - 1 + 1 = (b+1)/d :=
      Nat.sub_add_cancel (Nat.div_pos (Nat.gcd_le_right _ (by omega)) hd)
    refine ⟨(⟨((a+1)/d-1,(b+1)/d-1),?_⟩,d-1),?_⟩
    · simp only [prim,ha,hb]
      exact Nat.gcd_div_gcd_div_gcd_of_pos_left (by omega)
    · apply Prod.ext <;> apply Nat.succ.inj <;>
        simp only [scale,Nat.succ_eq_add_one,dil_succ,ha,hb,Nat.sub_add_cancel hd]
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

lemma primitiveSum {f : Pair → ℝ} {w : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hw : HasSum w b) (hb : 0 < b)
    (h : ∀ d p, f (scale d p) = f p * w d) :
    HasSum (fun p : P => f p.val) (a / b) := by
  have ht := splitPair.hasSum_iff.mpr hf
  have hs : HasSum (fun p : P => f p.val * b) a := by
    apply ht.prod_fiberwise
    intro p
    change HasSum (fun d => f (scale d p.val)) _
    simp_rw [h]
    exact hw.mul_left _
  simpa [hb.ne'] using hs.div_const b

def powN (i : ℕ) (s : ℝ) := ((i:ℝ)+1)^(-s)
lemma powDil (d i : ℕ) (s : ℝ) : powN (dil d i) s = powN d s * powN i s := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (dil_succ d i)
  push_cast at h
  unfold powN
  rw [h, Real.mul_rpow (by positivity) (by positivity)]

def tri (s : ℝ) (p : Pair) := if p.2 < p.1 then
  powN p.2 s * ((p.1:ℝ)+1)^(-s-1) else 0

lemma triSum {s : ℝ} (hs : s ∈ strip) :
    HasSum (tri s) (∑' n, term s n) := by
  have a := hs.1
  have ht : Summable (term s) := Summable.of_nonneg_of_le
    (fun n => by unfold term harmonic; positivity) (term_bound hs)
    ((seriesSum (show 1<2*s by linarith)).mul_left _)
  have row (n : ℕ) : HasSum (fun i => tri s (n,i)) (term s n) := by
    unfold term harmonic
    rw [Finset.sum_mul]
    simp only [tri,powN]
    have h := hasSum_sum_of_ne_finset_zero (f := fun i => tri s (n,i)) (s := Finset.range n)
      (by intro i hi; simp [tri,show ¬i<n by simpa using hi]) (L := .unconditional ℕ)
    convert h using 1
    · rfl
    apply Finset.sum_congr rfl
    intro i hi
    simp [tri,powN,Finset.mem_range.mp hi]
  have h : Summable (tri s) := by
    apply (summable_prod_of_nonneg (by intro p; simp only [Pi.zero_apply,tri,powN]; split <;> positivity)).2
    exact ⟨fun n => (row n).summable, by simp_rw [fun n => (row n).tsum_eq]; exact ht⟩
  exact (h.hasSum.prod_fiberwise row).unique ht.hasSum ▸ h.hasSum


lemma massSeries {s : ℝ} (hs : s ∈ strip) :
    HasSum (fun p : P => 2 * tri s p.val) (mass s) := by
  have a := hs.1
  have t : 1 < 2*s+1 := by linarith
  have hw : HasSum (fun d => powN d (2*s+1)) (zetaPos (2*s+1)) := (seriesSum t).hasSum
  have h := primitiveSum (triSum hs) hw (zero_lt_one.trans_le (zeta_bounds t).1)
  unfold mass
  rw [mul_div_assoc]
  apply HasSum.mul_left
  apply h
  intro d p
  have iff : dil d p.2 < dil d p.1 ↔ p.2 < p.1 := by
    rw [← Nat.add_lt_add_iff_right (k := 1),dil_succ,dil_succ]
    simp
  simp only [tri,scale,iff]
  split
  · have hd := congrArg (Nat.cast : ℕ → ℝ) (dil_succ d p.1)
    push_cast at hd
    rw [powDil,hd,Real.mul_rpow (by positivity) (by positivity)]
    unfold powN
    rw [show -(2*s+1) = -s+(-s-1) by ring,Real.rpow_add (by positivity : (0:ℝ)<d+1)]
    ring
  · ring

def oddN (s : ℝ) (i : ℕ) := if i%2 = 0 then powN i s else 0
lemma oddSum {r : ℝ} (hr : 1 < r) :
    HasSum (oddN r) ((1-(2:ℝ)^(-r))*zetaPos r) := by
  have h : HasSum (fun i => powN i r) (zetaPos r) := (seriesSum hr).hasSum
  have g : HasSum (fun i => powN i r - oddN r i) (0+(2:ℝ)^(-r)*zetaPos r) := by
    apply HasSum.even_add_odd
    · simp [oddN]
    · apply (h.mul_left _).congr_fun
      intro i
      have e : (2*i+1)%2 ≠ 0 := by omega
      simp only [oddN,e,ite_false,sub_zero,powN]
      push_cast
      rw [show 2*(i:ℝ)+1+1=2*(i+1) by ring,Real.mul_rpow (by norm_num) (by positivity)]
  rw [sub_mul,one_mul,← zero_add ((2:ℝ)^(-r)*zetaPos r)]
  simpa using h.sub g

def oddPair (s : ℝ) (p : Pair) := oddN s p.1 * oddN s p.2
def ratio (s : ℝ) := ((1-(2:ℝ)^(-2*s))*zetaPos (2*s))^2 /
  ((1-(2:ℝ)^(-4*s))*zetaPos (4*s))

lemma oddSeries {s : ℝ} (hs : s ∈ strip) :
    HasSum (fun p : P => oddPair (2*s) p.val) (ratio s) := by
  have a := hs.1
  have t : 1 < 2*s := by linarith
  have r : 1 < 4*s := by linarith
  have h := oddSum t
  have nn : 0 ≤ oddN (2*s) := by
    intro i; simp only [Pi.zero_apply,oddN,powN]; split <;> positivity
  unfold ratio
  rw [sq,neg_mul,neg_mul]
  apply primitiveSum (h.mul h (h.summable.mul_of_nonneg h.summable nn nn)) (oddSum r)
  · exact mul_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
      (zero_lt_one.trans_le (zeta_bounds r).1)
  intro d p
  have par (i : ℕ) : dil d i % 2 = 0 ↔ d%2 = 0 ∧ i%2 = 0 := by
    have h := Nat.odd_mul (m := d+1) (n := i+1)
    rw [← dil_succ] at h
    simp only [Nat.odd_iff] at h
    omega
  simp only [scale,oddN,par,powDil]
  split_ifs <;> simp_all only [and_self, and_false, false_and, not_true_eq_false,
    not_false_eq_true, zero_mul, mul_zero]
  (unfold powN; rw [show -(4*s) = -(2*s)+ -(2*s) by ring,
    Real.rpow_add (by positivity : (0:ℝ)<d+1)]; ring)
end Atlas
