import Graph
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Board
set_option maxHeartbeats 2200000

def Limits (p q : ℕ) (d k E S D M : ℝ) : Prop :=
  let a := alpha d p
  let C := M * (u d p + 1/(p:ℝ)) * u d p
  |Y p q a - k*E*S| ≤ C*(k*E*S) ∧
  |F p q a - E| ≤ C*E ∧
  |Z p q a - 2*(p:ℝ)^a*S*(1+t d p q-D*u d p)| ≤ C*(2*(p:ℝ)^a*S)

lemma normBound {U N W C H : ℝ} (np : 0<N) (wp : 0<W)
    (h : |U-N*H| ≤ C*W*N) : |(U/N-H)/W| ≤ C := by
  rw [div_sub' np.ne',abs_div,abs_of_pos wp,abs_div,abs_of_pos np,div_le_iff₀ wp,div_le_iff₀ np]
  simpa only [mul_comm H N] using h

lemma attach {p q : ℕ} {d k E S D M : ℝ}
    (pp : 2≤p) (pq : p<q) (hk : 0<k) (he : 0<E) (hs : 0<S)
    (hl : Limits p q d k E S D M) :
    Side d p q k D M (x p q (alpha d p) k E S)
      (e p q (alpha d p) E) (z p q (alpha d p) S) (A p q (alpha d p)) := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have w : 0<u d p := by unfold u scale; positivity
  obtain ⟨g,i,j⟩ := hl
  refine ⟨by exact_mod_cast (by omega : 0<q),?_,?_,?_,response pp pq _ hk he hs⟩
  · exact normBound (by positivity : 0<k*E*S) w (by rw [mul_one];exact g)
  · exact normBound he w (by rw [mul_one];exact i)
  rw [show (z p q (alpha d p) S - 1)/u d p - (t d p q/u d p-D) =
       (z p q (alpha d p) S - (1+t d p q-D*u d p))/u d p by field_simp;ring]
  exact normBound (by positivity : 0<2*(p:ℝ)^(alpha d p)*S) w j

variable {ι : Type*} {l : Filter ι} {P Q R : ι → ℕ} {k E S D : ι → ℝ} {K H d M : ℝ}
def obs (d : ℝ) (p q : ℕ) := A p q (alpha d p)
def coord (d k : ℝ) (p q : ℕ) := r d p q k
theorem graphLaw (hp : Tendsto (fun i => (P i:ℝ)) l atTop)
    (hk : Tendsto k l (𝓝 K)) (kp : 0<K) (hd : Tendsto D l (𝓝 H))
    (hl : Tendsto (fun i => coord d (k i) (P i) (Q i)) l (𝓝 1))
    (hr : Tendsto (fun i => coord d (k i) (P i) (R i)) l (𝓝 1))
    (order : ∀ᶠ i in l, 2≤P i ∧ P i<Q i ∧ P i<R i ∧ 0<E i ∧ 0<S i)
    (sep : ∀ᶠ i in l, coord d (k i) (P i) (Q i)<coord d (k i) (P i) (R i) ∧
      coord d (k i) (P i) (Q i)≤1 ∧ 1≤coord d (k i) (P i) (R i))
    (left : ∀ᶠ i in l, Limits (P i) (Q i) d (k i) (E i) (S i) (D i) M)
    (right : ∀ᶠ i in l, Limits (P i) (R i) d (k i) (E i) (S i) (D i) M) :
    Tendsto (fun i => readout d (P i) (k i) (Q i) (R i) (obs d (P i) (Q i)) (obs d (P i) (R i)))
      l (𝓝 (profile H K d)) := by
  have pos := hk.eventually (lt_mem_nhds kp)
  have a := (order.and (pos.and left)).mono fun i h =>
    attach h.1.1 h.1.2.1 h.2.1 h.1.2.2.2.1 h.1.2.2.2.2 h.2.2
  have b := (order.and (pos.and right)).mono fun i h =>
    attach h.1.1 h.1.2.2.1 h.2.1 h.1.2.2.2.1 h.1.2.2.2.2 h.2.2
  exact pairLaw hp hk kp hd hl hr sep a b
#print axioms graphLaw
end Pairing.Board
