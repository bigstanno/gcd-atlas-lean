import ConstantsAt
import PairedPrimes
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Coef
set_option maxHeartbeats 2500000
variable {ι : Type*} {l : Filter ι} {P Q R : ι → ℕ} {d M : ℝ}
lemma pos : 0<S star ∧ 0<E star ∧ 0<K star ∧ 0<D star := by
  have a : 2≤star := by linarith [starBounds.1]
  have b := starBounds.2.le
  have s : 0<S star := colN.pos a b 0 (by norm_num [one])
  have e : 0<E star := edgeN.pos a b (1,0) (by norm_num [reduced,j])
  have t := triN.pos a b (1,0) (by norm_num [off])
  have u := peakN.pos a b 0 (by norm_num [one])
  have v : 0<star-1 := by linarith
  unfold K X D
  exact ⟨s,e,by positivity,by positivity⟩

lemma limits {a : ι → ℝ} (ha : Tendsto a l (𝓝 star)) :
    Tendsto (fun i => K (a i)) l (𝓝 (K star)) ∧
    Tendsto (fun i => D (a i)) l (𝓝 (D star)) := by
  obtain ⟨s,e,_⟩ := pos
  have sl : Tendsto (fun i => S (a i)) l (𝓝 (S star)) := colN.lim ha
  have el : Tendsto (fun i => E (a i)) l (𝓝 (E star)) := edgeN.lim ha
  have two : Tendsto (fun _ : ι => (2:ℝ)) l (𝓝 2) := tendsto_const_nhds
  have v : 0<star-1 := by linarith [starBounds.1]
  exact ⟨((triN.lim ha).add ((peakN.lim ha).const_mul 2)).div (el.mul sl) (mul_pos e s).ne',
    ((two.rpow ha (Or.inl (by norm_num))).add (two.rpow ha.neg (Or.inl (by norm_num)))).div
      ((ha.sub_const 1).mul sl) (mul_pos v s).ne'⟩

def exponent (d : ℝ) (p : ℕ) := alpha d p
def target (d : ℝ) (p : ℕ) := Board.aim d (K (exponent d p)) p
def estimates (d M : ℝ) (p q : ℕ) :=
  let a := exponent d p
  Board.Parts p q a d (K a) (E a) (S a) (D a) M
def reading (d : ℝ) (p q r : ℕ) :=
  readout d p (K (exponent d p)) q r (Board.obs d p q) (Board.obs d p r)
theorem law (hp : Tendsto (fun i => (P i:ℝ)) l atTop)
    (adj : ∀ᶠ i in l, Board.Adjacent (target d (P i)) (Q i) (R i))
    (left : ∀ᶠ i in l, estimates d M (P i) (Q i))
    (right : ∀ᶠ i in l, estimates d M (P i) (R i)) :
    Tendsto (fun i => reading d (P i) (Q i) (R i)) l (𝓝 (profile (D star) (K star) d)) := by
  have ha : Tendsto (fun i => exponent d (P i)) l (𝓝 star) := moving hp d
  obtain ⟨k,h⟩ := limits ha
  obtain ⟨s,e,kp,_⟩ := pos
  have b : ∀ᶠ i in l, 0<E (exponent d (P i)) ∧ 0<S (exponent d (P i)) :=
    ((edgeN.lim ha).eventually (lt_mem_nhds e)).and ((colN.lim ha).eventually (lt_mem_nhds s))
  exact Board.pairedPrimes (d:=d) (M:=M) (Q:=Q) (R:=R) hp k kp h b adj left right
#print axioms pos
#print axioms limits
#print axioms law
end Pairing.Coef
