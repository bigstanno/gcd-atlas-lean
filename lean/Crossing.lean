import Result
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace Arrival

def Crossing (a b : ℝ) (q : ℕ) : Prop :=
  E a q < Q a q ∧ Q b q < E b q ∧ ∃ s ∈ Ioo a b, Q s q = E s q

lemma between {a b : ℝ} {q : ℕ} (hab : a < b) (l : E a q < Q a q) (u : Q b q < E b q) :
    Crossing a b q := by
  have x := sub_pos.mpr l
  have y := sub_neg.mpr u
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc' hab.le (continuous_score q).continuousOn
    (show (0:ℝ) ∈ Icc (Q b q - E b q) (Q a q - E a q) from ⟨y.le,x.le⟩)
  refine ⟨l,u,s,⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩,sub_eq_zero.mp h⟩
  · intro w; subst s; exact x.ne h.symm
  · intro w; subst s; exact y.ne h

lemma bracket {r : ℝ} (hr : r ∈ Ioo lo hi) (eq : numerator r = denominator r)
    {a b : ℝ} (ha : a ∈ Ioo (1/2 : ℝ) r) (hb : b ∈ Ioo r (1 : ℝ)) :
    ∀ᶠ q in along, Crossing a b q := by
  have ab := ha.2.trans hb.1
  have sa : a ∈ strip := ⟨ha.1,ab.trans hb.2⟩
  have sb : b ∈ strip := ⟨ha.1.trans ab,hb.2⟩
  have low := (limE sa).eventually_lt (limQ sa) (sub_pos.mp ((signs hr eq).1 a ha))
  have high := (limQ sb).eventually_lt (limE sb) (sub_neg.mp ((signs hr eq).2 b hb))
  filter_upwards [low,high] with q l h
  exact between ab ((mul_lt_mul_iff_right₀ (normPos _ _)).mp l)
    ((mul_lt_mul_iff_right₀ (normPos _ _)).mp h)

lemma threshold {P : ℕ → Prop} (h : ∀ᶠ q in along, P q) :
    ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p → P (p-1) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (eventually_inf_principal.mp h)
  refine ⟨n+1,fun p hp pr => hn (p-1) (by omega) ?_⟩
  change Nat.Prime (p-1+1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]

theorem transfer :
    ∃ r ∈ Ioo lo hi, PrimeAtlas.C r = PrimeAtlas.Y r ∧
      (∀ s ∈ strip, Tendsto (fun q => Q s q / E s q) along (𝓝 1) ↔ s = r) ∧
      ∀ a ∈ Ioo (1/2 : ℝ) r, ∀ b ∈ Ioo r (1:ℝ),
        ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p → Crossing a b (p-1) := by
  obtain ⟨r,hr,h,uniq⟩ := checked_root Euler.certified
  have rs : r ∈ strip := ⟨lt_trans (by norm_num [lo] : (1/2:ℝ)<lo) hr.1,
    lt_trans hr.2 (by norm_num [hi] : hi < 1)⟩
  have eq := (div_eq_one_iff_eq (denom_estimate rs).1.ne').mp h
  refine ⟨r,hr,eq,?_,fun _ ha _ hb => threshold (bracket hr eq ha hb)⟩
  intro s hs
  constructor
  · exact fun lim => uniq s hs (tendsto_nhds_unique (finite_limit hs) lim)
  · rintro rfl
    have h' : PrimeAtlas.C s / PrimeAtlas.Y s = 1 := h
    exact h' ▸ finite_limit hs

theorem eventual_crossing :
    ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
      Crossing (27737560827/34359738368) (27737560833/34359738368) (p-1) := by
  obtain ⟨r,hr,_,_,h⟩ := transfer
  exact h lo ⟨by norm_num [lo],hr.1⟩ hi ⟨hr.2,by norm_num [hi]⟩
end Arrival
