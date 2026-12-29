import GraphLaw
namespace Pairing.Board
noncomputable section
set_option maxHeartbeats 2400000
variable {p q : ℕ} {a d k E S D M : ℝ}

def trunc (p : ℕ) (a S : ℝ) := S - ∑ i ∈ Finset.range (2*p-1),
  (((Nat.gcd 2 (i+1) : ℝ)^2)/((i:ℝ)+1))^a
def mass (p q : ℕ) (a : ℝ) := (∑ i, b p q a i)-(p:ℝ)^a
def remain (p q : ℕ) (a S : ℝ) := mass p q a-(S-trunc p a S-1/(p:ℝ)^a)
def cross (p q : ℕ) (a : ℝ) := Z p q a-2*(p:ℝ)^a*mass p q a
def budget (d M : ℝ) (p : ℕ) := M*(u d p+1/(p:ℝ))*u d p

structure Parts (p q : ℕ) (a d k E S D M : ℝ) : Prop where
  tailLow : 0 ≤ trunc p a S-S*D*u d p
  tailHigh : trunc p a S-S*D*u d p ≤ budget d M p*S/4
  small : 1/(p:ℝ)^a ≤ budget d M p*S/4
  residual : |remain p q a S-S*t d p q| ≤ budget d M p*S/4
  ordinary : 0 ≤ cross p q a ∧ cross p q a ≤ budget d M p*S*(p:ℝ)^a/2
  cutoff : 0 ≤ k*E*S-Y p 1 a ∧ k*E*S-Y p 1 a ≤ budget d M p*(k*E*S)
  extra : 0 ≤ Y p q a-Y p 1 a ∧ Y p q a-Y p 1 a ≤ budget d M p*(k*E*S)
  degree : 0 ≤ (m p q:ℝ)*(E-F p q a) ∧
    (m p q:ℝ)*(E-F p q a) ≤ budget d M p*E*(m p q:ℝ)

lemma assemble (pp : 2≤p) (pq : p<q) (v : Parts p q (alpha d p) d k E S D M) :
    Limits p q d k E S D M := by
  let a := alpha d p
  have p0 : 0<p := by omega
  have mp : (0:ℝ)<m p q := by
    have := Nat.le_mul_of_pos_right p (by omega : 0<q)
    exact_mod_cast (by unfold m;omega : 0<m p q)
  have u0 : 0<(p:ℝ)^a := by positivity
  have tiny : 0<1/(p:ℝ)^a := by positivity
  change Parts p q a d k E S D M at v
  change |Y p q a-k*E*S| ≤ budget d M p*(k*E*S) ∧
    |F p q a-E| ≤ budget d M p*E ∧
    |Z p q a-2*(p:ℝ)^a*S*(1+t d p q-D*u d p)| ≤ budget d M p*(2*(p:ℝ)^a*S)
  refine ⟨?_,?_,?_⟩
  · rw [abs_le];constructor <;> linarith only [v.cutoff.1,v.cutoff.2,v.extra.1,v.extra.2]
  · apply (mul_le_mul_iff_left₀ mp).mp
    rw [show |F p q a-E| * (m p q:ℝ) = |(F p q a-E)*(m p q:ℝ)| by rw [abs_mul,abs_of_pos mp],abs_le]
    constructor <;> linarith only [v.degree.1,v.degree.2]
  have h := abs_le.mp v.residual
  unfold remain at h
  have f := v.ordinary
  unfold cross at f
  have g := mul_le_mul_of_nonneg_left v.tailLow u0.le
  rw [abs_le]
  constructor <;> linarith only [g,f.1,f.2,mul_le_mul_of_nonneg_left h.1 u0.le,
     mul_le_mul_of_nonneg_left h.2 u0.le,mul_le_mul_of_nonneg_left v.tailHigh u0.le,
     mul_le_mul_of_nonneg_left v.small u0.le,mul_nonneg u0.le tiny.le]
#print axioms assemble
end
end Pairing.Board
