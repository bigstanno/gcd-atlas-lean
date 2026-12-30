import Align
import Runner
import AXLimit

noncomputable section
namespace Pairing.Work.Growth.Dichotomy
open Filter Finset Board Topology
open scoped Classical
set_option maxHeartbeats 2100000
variable {n : ℕ}

/-- Universal high-exponent limit on the original ordered, diagonal-free score. -/
theorem axDichotomy (hn : 4 ≤ n) :
    Tendsto (fun a : ℝ => nScore a n) atTop
      (𝓝 (if IsPersistent n then (if 2 ∣ n then (n:ℝ)-1 else (n:ℝ)-2) else 0)) := by
  obtain ⟨b,hb,hv,he,hm⟩ := aligned hn (runner hn)
  exact jointLimit hn (IsPersistent n) b hb (fun _ hk => edgeLe hk) (edgeCount _) hv he hm

theorem axPersistent (hn : 4 ≤ n) (hp : IsPersistent n) :
    Tendsto (fun a : ℝ => nScore a n) atTop
      (𝓝 (if 2 ∣ n then (n:ℝ)-1 else (n:ℝ)-2)) ∧
    3 ≤ (if 2 ∣ n then (n:ℝ)-1 else (n:ℝ)-2) := by
  refine ⟨by simpa only [ite_eq_left hp] using axDichotomy hn,?_⟩
  split
  · have : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    linarith

theorem axDecay (hn : 4 ≤ n) (hp : ¬ IsPersistent n) :
    Tendsto (fun a : ℝ => nScore a n) atTop (𝓝 0) := by
  simpa only [ite_eq_right hp] using axDichotomy hn

theorem axZeroIff (hn : 4 ≤ n) :
    Tendsto (fun a : ℝ => nScore a n) atTop (𝓝 0) ↔ ¬ IsPersistent n := by
  refine ⟨fun h hp => ?_,axDecay hn⟩
  obtain ⟨lim,ge⟩ := axPersistent hn hp
  have := tendsto_nhds_unique lim h
  linarith

theorem axSharp (hn : 4 ≤ n) :
    Tendsto (fun a : ℝ => nScore a n) atTop (𝓝 3) ↔ n = 4 ∨ n = 5 := by
  constructor
  · intro h
    have e := tendsto_nhds_unique (axDichotomy hn) h
    split at e
    · split at e
      · left
        exact_mod_cast (show (n:ℝ) = 4 by linarith)
      · right
        exact_mod_cast (show (n:ℝ) = 5 by linarith)
    · norm_num at e
  · rintro (rfl|rfl)
    · have hp : IsPersistent 4 := Or.inl (by decide)
      convert (axPersistent hn hp).1 using 2; norm_num
    · have hp : IsPersistent 5 := by
        refine Or.inr ⟨by decide,fun r pr rd h => ?_⟩
        have := Nat.le_of_dvd (by decide : 0 < 5) rd
        have e : Nat.minFac 5 = 5 := (by decide : Nat.Prime 5).minFac_eq
        omega
      convert (axPersistent hn hp).1 using 2; norm_num

#print axioms axSharp
#print axioms axPersistent
#print axioms axDecay
#print axioms axDichotomy
#print axioms axZeroIff
end Pairing.Work.Growth.Dichotomy
