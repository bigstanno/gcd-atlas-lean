import GapLim03
import Decay03
import Result03
open Atlas Arrival Filter Set
open scoped Topology
noncomputable section
namespace Study03
set_option maxHeartbeats 2400000

def otherArrivals : Filter ℕ := atTop ⊓ 𝓟 {n | ¬ rev n}

theorem escape (B : ℝ) : ∀ᶠ n : ℕ in atTop, ¬ rev n → B < Study03.ratio n := by
  let c := max B 1
  have cp : 0<c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have u := envelopeLim.const_mul 8
  rw [mul_zero] at u
  filter_upwards [eventually_ge_atTop 145,u.eventually
    (Iio_mem_nhds (by positivity : 0 < 1/c))] with n hn h nr
  have g : 1/Study03.ratio n < 1/c := lt_of_le_of_lt (gapBound hn nr) h
  have a : 0 < Study03.ratio n :=
    div_pos (by
      rw [observed_eq]
      exact pairPos (by omega) (fun i j => mul_pos (mul_pos (kn i j) (kn _ _)) (kn _ _)))
      (expected_pos (by omega))
  exact lt_of_le_of_lt (le_max_left B 1) ((one_div_lt_one_div a cp).mp g)

theorem divergence : Tendsto Study03.ratio otherArrivals atTop :=
  tendsto_atTop.2 fun b => eventually_inf_principal.mpr
    ((escape b).mono fun _ h nr => (h nr).le)

/-- Arbitrary products of two integers at least three. -/
theorem products (B : ℝ) : ∃ N : ℕ, ∀ k t : ℕ, 3 ≤ k → 3 ≤ t → N ≤ k*t →
    B < Study03.ratio (k*t) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (escape B)
  refine ⟨N,fun k t hk ht hn => h _ hn ?_⟩
  rintro ⟨_,d,hp⟩
  have e : k*t=2*(k*t/2) := (Nat.mul_div_cancel' d).symm
  rcases (Nat.prime_two.dvd_mul.mp d) with a|a
  · obtain ⟨x,rfl⟩ := a
    rw [mul_assoc] at e hp
    rw [← Nat.eq_of_mul_eq_mul_left (by decide : 0<2) e] at hp
    rcases (Nat.dvd_prime hp).mp (dvd_mul_left t x) with q|q
    · omega
    · have : 2≤x := by omega
      nlinarith
  · obtain ⟨x,rfl⟩ := a
    rw [mul_left_comm] at e hp
    rw [← Nat.eq_of_mul_eq_mul_left (by decide : 0<2) e] at hp
    rcases (Nat.dvd_prime hp).mp (dvd_mul_right k x) with q|q
    · omega
    · have : 2≤x := by omega
      nlinarith

theorem fixedMultiplier {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun t : ℕ => Study03.ratio (k*t)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,h⟩ := products b
  filter_upwards [eventually_ge_atTop (max N 3)] with t ht
  exact (h k t hk (by omega) (le_trans (by omega : N≤t)
    (Nat.le_mul_of_pos_left t (by omega)))).le
#print axioms decay
#print axioms divergence
#print axioms products
#print axioms fixedMultiplier
end Study03
