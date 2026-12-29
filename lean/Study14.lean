import Locked
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace PrimeAtlas
open Arrival

/-- p is the prime, n=2p is the arrival. The internal index q is p-1. -/
def observed (p : ℕ) (s : ℝ) := Q s (p-1)
def freeMean (p : ℕ) (s : ℝ) := Arrival.E s (p-1)
def fixedMean (p : ℕ) (s : ℝ) := locked s (p-1)
def primeFilter : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | Nat.Prime p}

lemma shift : Tendsto (fun p : ℕ => p-1) primeFilter along := by
  apply tendsto_def.2
  intro S h
  have ev : ∀ᶠ q in along, q ∈ S := h
  obtain ⟨N,hN⟩ := threshold ev
  exact eventually_inf_principal.mpr (eventually_atTop.mpr ⟨N,hN⟩)

theorem ratio_limit {s : ℝ} (hs : s ∈ Ioo (1/2 : ℝ) 1) :
    Tendsto (fun p => observed p s / freeMean p s) primeFilter (𝓝 (C s / Y s)) :=
  (finite_limit hs).comp shift

theorem strongest {p : ℕ} (hp : p.Prime) (large : 5 ≤ p) {s : ℝ} (hs : 0<s)
    {i : ℕ} (lo : 0 < i) (hi : i < 2*p) (ne : i ≠ p) :
    v s (p-1) (i-1) < v s (p-1) (p-1) := by
  have h : (p-1+1).Prime := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have b : i-1 < M (p-1) := by unfold M; omega
  have q : (4:ℝ) < size (p-1) := by
    rw [← castSize]; exact_mod_cast (show 4 < p-1+1 by omega)
  have m : 0 < size (M (p-1))^s := Real.rpow_pos_of_pos (sizePos _) _
  apply (mul_lt_mul_iff_right₀ m).mp
  change scaled s (p-1) (i-1) < scaled s (p-1) (p-1)
  rw [ordinary s h b (by omega),mainWeight,base]
  have low : powN (i-1) s ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  have pw : par s (i-1) ≤ (4:ℝ)^s := by
    unfold par weight
    split
    · exact Real.one_le_rpow (by norm_num) hs.le
    · rw [show (2:ℝ)*s = (↑(2:ℕ):ℝ)*s by norm_num,Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
      norm_num
  exact lt_of_le_of_lt (mul_le_mul pw low (pos _ _).le (by positivity))
    (by rw [mul_one]; exact Real.rpow_lt_rpow (by norm_num) q hs)

theorem crossing_transfer :
    ∃ r ∈ Ioo (27737560827/34359738368:ℝ) (27737560833/34359738368),
      C r = Y r ∧
      ∀ a ∈ Ioo (1/2:ℝ) r, ∀ b ∈ Ioo r (1:ℝ),
        ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
          freeMean p a < observed p a ∧ observed p b < freeMean p b ∧
          ∃ t ∈ Ioo a b, observed p t = freeMean p t := by
  obtain ⟨r,hr,eq,_,h⟩ := transfer
  exact ⟨r,hr,eq,h⟩

theorem eventual_reversal :
    ∃ r ∈ Ioo (27737560827/34359738368:ℝ) (27737560833/34359738368),
      C r = Y r ∧
      ∀ s ∈ Ioo (1/2:ℝ) 1, s ≠ r →
        ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
          fixedMean p s < observed p s ∧
          (s < r → freeMean p s < observed p s) ∧
          (r < s → observed p s < freeMean p s) := by
  obtain ⟨r,hr,eq,_,_⟩ := transfer
  refine ⟨r,hr,eq,?_⟩
  intro s hs ne
  have h := signs hr eq
  suffices t : ∀ᶠ q in along, locked s q < Q s q ∧
      (s < r → Arrival.E s q < Q s q) ∧ (r < s → Q s q < Arrival.E s q) from threshold t
  rcases lt_or_gt_of_ne ne with l|l
  · have a := (limE hs).eventually_lt (limQ hs) (sub_pos.mp (h.1 s ⟨hs.1,l⟩))
    filter_upwards [locked_below hs,a] with q b c
    exact ⟨b,fun _ => (mul_lt_mul_iff_right₀ (normPos s q)).mp c,fun t => absurd t l.not_gt⟩
  · have a := (limQ hs).eventually_lt (limE hs) (sub_neg.mp (h.2 s ⟨l,hs.2⟩))
    filter_upwards [locked_below hs,a] with q b c
    exact ⟨b,fun t => absurd t l.not_gt,fun _ => (mul_lt_mul_iff_right₀ (normPos s q)).mp c⟩
end PrimeAtlas
