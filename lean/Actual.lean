import FullLaw
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

open Classical in
lemma adjacent_large : ∀ᶠ t : ℝ in atTop, ∃ z : ℕ × ℕ, Adjacent t z.1 z.2 := by
  filter_upwards [bracket (by norm_num : (0:ℝ)<1)] with t h
  obtain ⟨x,y,hx,hy,_,lx,ly,_⟩ := h
  let s := (range y).filter fun n : ℕ => n.Prime ∧ (n:ℝ)<t
  have xm : x∈s := mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast lx.trans ly),hx,lx⟩
  have sn : s.Nonempty := ⟨x,xm⟩
  have up : ∃ n : ℕ, n.Prime ∧ t<n := ⟨y,hy,ly⟩
  obtain ⟨_,a,b⟩ := mem_filter.mp (max'_mem s sn)
  refine ⟨(s.max' sn,Nat.find up),a,(Nat.find_spec up).1,b,(Nat.find_spec up).2,?_,?_⟩
  · intro n hn h
    exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast h.trans ly),hn,h⟩)
  intro n hn h
  exact Nat.find_min' up ⟨hn,h⟩

open Classical in
def nearest (t : ℝ) := if h : ∃ z : ℕ × ℕ, Adjacent t z.1 z.2 then h.choose else (0,0)
def sample (d : ℝ) (p : ℕ) := reading d p (nearest (target d p)).1 (nearest (target d p)).2
def primeFilter := (atTop : Filter ℕ) ⊓ 𝓟 {p : ℕ | p.Prime}
theorem live : primeFilter.NeBot := by
  rw [primeFilter,← frequently_iff_neBot]
  exact frequently_atTop.2 (fun n => Nat.exists_infinite_primes n)
theorem actual (d : ℝ) :
    Tendsto (sample d) primeFilter (𝓝 (profile (D star) (K star) d)) := by
  have hp : Tendsto (fun i : ℕ => (i:ℝ)) primeFilter atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have hk := (limits (moving hp d)).1
  have h := aimLimit hp hk Coef.pos.2.2.1 d
  have pr : ∀ᶠ i in primeFilter, Nat.Prime i :=
    eventually_inf_principal.mpr (Eventually.of_forall (fun _ a => a))
  apply crossover (d:=d) (L:=fun p => (nearest (target d p)).1)
    (H:=fun p => (nearest (target d p)).2) hp pr
  filter_upwards [h.eventually adjacent_large] with i v
  change ∃ z : ℕ × ℕ, Adjacent (target d i) z.1 z.2 at v
  rw [nearest,dite_eq_left v]
  exact v.choose_spec

def pivot0 := pivot (D star) (K star)
theorem eventualSides {d e : ℝ} (hd : d<pivot0) (he : pivot0<e) :
    ∀ᶠ p in primeFilter, sample d p < 0 ∧ 0 < sample e p := by
  have k := Coef.pos.2.2.1
  have b := Coef.pos.2.2.2
  exact ((actual d).eventually (gt_mem_nhds ((enter b k).1.mpr hd))).and
    ((actual e).eventually (lt_mem_nhds ((enter b k).2.2.mpr he)))
#print axioms actual
#print axioms live
end Pairing.Work
