import ZConvex

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2200000

/-- A proper divisor is at most half the positive integer it divides. -/
private theorem zcDouble {a n : ℕ} (pos : 0 < n) (d : a ∣ n) (ne : a ≠ n) :
    2*a ≤ n := by
  obtain ⟨b,rfl⟩ := d
  have b2 : 2 ≤ b := by
    by_contra! lt
    interval_cases b <;> simp_all
  simpa [mul_comm] using Nat.mul_le_mul_left a b2

/-- Splitting a divisor across two factors shows that if the first factor
    misses it, the second contains a prime at least its least prime factor. -/
private theorem zcMissing {p D g t : ℕ} (lab : p = D.minFac)
    (dvd : D ∣ g*t) (miss : ¬ D ∣ g) : ∃ l : ℕ, l.Prime ∧ p ≤ l ∧ l ∣ t := by
  obtain ⟨u,v,hu,hv,eq⟩ := Nat.dvd_mul.mp dvd
  have ne : v ≠ 1 := by
    intro e
    rw [e,mul_one] at eq
    exact miss (eq ▸ hu)
  have prime := Nat.minFac_prime ne
  have d : v ∣ D := eq ▸ dvd_mul_left v u
  refine ⟨v.minFac, prime, ?_, (Nat.minFac_dvd v).trans hv⟩
  rw [lab]
  exact Nat.minFac_le_of_dvd prime.two_le ((Nat.minFac_dvd v).trans d)

/-- When a divides b and b divides n strictly, both steps in this chain
    contribute, and one contains a prime at least p. -/
private theorem zcChain {p D a b n : ℕ} (lab : p = D.minFac) (dvd : D ∣ n)
    (pb : 0 < b) (bn : b < n) (ne : a ≠ b)
    (ab : a ∣ b) (d : b ∣ n) (miss : ¬ D ∣ a) : (2*p)*a ≤ n := by
  obtain ⟨u,rfl⟩ := ab
  obtain ⟨v,rfl⟩ := d
  have u2 : 2 ≤ u := by
    by_contra! lt
    interval_cases u <;> simp_all
  have v2 : 2 ≤ v := by
    by_contra! lt
    interval_cases v <;> simp_all
  obtain ⟨l,hl,pl,div⟩ := zcMissing lab
    (show D ∣ a*(u*v) by rwa [← mul_assoc]) miss
  have big : 2*p ≤ u*v := by
    rcases hl.dvd_mul.mp div with h | h
    · rw [mul_comm 2]
      exact Nat.mul_le_mul (pl.trans (Nat.le_of_dvd (by omega) h)) v2
    · exact Nat.mul_le_mul u2 (pl.trans (Nat.le_of_dvd (by omega) h))
  rw [mul_comm (2*p),mul_assoc a]
  exact Nat.mul_le_mul_left a big

private theorem zcSide {p D a b n : ℕ} (lab : p = D.minFac) (dvd : D ∣ n)
    (pa : 0 < a) (pb : 0 < b) (bn : b < n)
    (ne : a ≠ b) (miss : ¬ D ∣ a) :
    2*p * (a.gcd b * a.gcd n * b.gcd n) ≤ a*b*n := by
  have edge : p * a.gcd n ≤ n := by
    obtain ⟨t,ht⟩ := Nat.gcd_dvd_right a n
    obtain ⟨l,_,pl,dl⟩ := zcMissing lab (show D ∣ a.gcd n * t by rwa [← ht])
      (fun h => miss (h.trans (Nat.gcd_dvd_left a n)))
    have tp : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega, mul_zero] at ht
      omega
    calc
      p * a.gcd n = a.gcd n * p := Nat.mul_comm _ _
      _ ≤ a.gcd n * t := Nat.mul_le_mul_left _ (pl.trans (Nat.le_of_dvd tp dl))
      _ = n := ht.symm
  by_cases ab : a.gcd b = a
  · by_cases d : b.gcd n = b
    · have hab := Nat.gcd_eq_left_iff_dvd.mp ab
      have hbn := Nat.gcd_eq_left_iff_dvd.mp d
      have key := zcChain lab dvd pb bn ne hab hbn miss
      rw [ab,d,Nat.gcd_eq_left (hab.trans hbn)]
      calc
        2*p * (a*a*b) = a*b*(2*p*a) := by ring
        _ ≤ a*b*n := Nat.mul_le_mul_left _ key
    · have small := zcDouble pb (Nat.gcd_dvd_left b n) d
      rw [ab]
      calc
        2*p * (a * a.gcd n * b.gcd n) = a * (2*b.gcd n) * (p*a.gcd n) := by ring
        _ ≤ a*b*n := Nat.mul_le_mul (Nat.mul_le_mul_left _ small) edge
  · have small := zcDouble pa (Nat.gcd_dvd_left a b) ab
    have bb := Nat.le_of_dvd pb (Nat.gcd_dvd_left b n)
    calc
      2*p * (a.gcd b * a.gcd n * b.gcd n) = (2*a.gcd b) * b.gcd n * (p*a.gcd n) := by ring
      _ ≤ a*b*n := Nat.mul_le_mul (Nat.mul_le_mul small bb) edge

private theorem zcRaw {p D a b n : ℕ} (lab : p = D.minFac) (dvd : D ∣ n)
    (len : n ≤ 2*D) (pa : 0 < a) (pb : 0 < b) (an : a < n) (bn : b < n)
    (ne : a ≠ b) : 2*p * (a.gcd b * a.gcd n * b.gcd n) ≤ a*b*n := by
  have one (x : ℕ) (px : 0 < x) (xn : x < n) (d : D ∣ x) : D = x := by
    by_contra e
    exact (not_le_of_gt xn) (len.trans (zcDouble px d e))
  by_cases d : D ∣ a
  · have miss : ¬ D ∣ b := fun h => ne ((one a pa an d).symm.trans (one b pb bn h))
    have side := zcSide lab dvd pb pa an ne.symm miss
    rw [Nat.gcd_comm b a,mul_comm b a] at side
    exact le_trans (by ring_nf; exact le_rfl) side
  · exact zcSide lab dvd pa pb bn ne d

private theorem zcKernel (i j : ℕ) : Arrival.kernel 1 i j =
    (Nat.gcd (i+1) (j+1) : ℝ)^2 / ((↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ)) := by
  simp only [Arrival.kernel, Atlas.powN, Arrival.geom, mul_one, Real.rpow_neg_one,
    Real.rpow_two, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem zcReal {p a b n : ℕ} (pp : 0 < p)
    (pa : 0 < a) (pb : 0 < b) (pn : 0 < n)
    (key : 2*p * (a.gcd b * a.gcd n * b.gcd n) ≤ a*b*n) :
    ((a.gcd b : ℝ)^2 / ((a:ℝ)*b)) *
      (((a.gcd n : ℝ)^2 / ((a:ℝ)*n)) * ((b.gcd n : ℝ)^2 / ((b:ℝ)*n))) ≤
        Study03.unit3 p := by
  have realKey : 2*(p:ℝ) * ((a.gcd b : ℝ) * a.gcd n * b.gcd n) ≤ (a:ℝ)*b*n := by
    exact_mod_cast key
  have square := pow_le_pow_left₀ (by positivity) realKey 2
  rw [Study03.unit3, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [square]


/-- The observed triangle cap holds uniformly for every n ≥ 4. -/
theorem zCap {n : ℕ} (hn : 4 ≤ n) :
    ∀ i j : Fin (n-1), i ≠ j → zAtom 1 i j ≤ Study03.unit3 (Study03.ell n) := by
  have props : Study03.part n ∣ n ∧ n ≤ 2 * Study03.part n := by
    unfold Study03.part
    split
    · rename_i he
      change n % 4 = 2 at he
      exact ⟨⟨2,by omega⟩,by omega⟩
    · exact ⟨dvd_refl _,by omega⟩
  have pp : 0 < Study03.ell n := Nat.minFac_pos _
  have pn : 0 < n := by omega
  intro i j ne
  have ni : (i:ℕ) + 1 < n := by omega
  have nj : (j:ℕ) + 1 < n := by omega
  have neq : (i:ℕ) + 1 ≠ (j:ℕ) + 1 := by
    intro eq
    exact ne (Fin.ext (by omega))
  change Arrival.kernel 1 i j *
    (Arrival.kernel 1 i (n-1) * Arrival.kernel 1 j (n-1)) ≤ _
  rw [zcKernel, zcKernel i (n-1), zcKernel j (n-1), Nat.sub_add_cancel pn]
  apply zcReal pp (Nat.succ_pos _) (Nat.succ_pos _) pn
  exact zcRaw rfl props.1 props.2 (Nat.succ_pos _) (Nat.succ_pos _) ni nj neq

#print axioms zCap
end Pairing.Work.Growth
