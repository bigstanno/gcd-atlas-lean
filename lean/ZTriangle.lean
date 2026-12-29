import PIdentity

noncomputable section
namespace Pairing.Work.Growth
open Board Finset
set_option maxHeartbeats 2200000

/-- A proper divisor is at most half the positive integer it divides. -/
private theorem zDouble {a n : ℕ} (pos : 0 < n) (d : a ∣ n) (ne : a ≠ n) :
    2*a ≤ n := by
  obtain ⟨b,rfl⟩ := d
  have b2 : 2 ≤ b := by
    by_contra! lt
    interval_cases b <;> simp_all
  simpa [mul_comm] using Nat.mul_le_mul_left a b2

/-- If the first factor misses pq, the other has a prime divisor at least p.
    Cancellation also handles the case p = q. -/
private theorem zMissing {p q g t : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
    (eq : 2*(p*q) = g*t) (miss : ¬ p*q ∣ g) :
    ∃ l : ℕ, l.Prime ∧ p ≤ l ∧ l ∣ t := by
  by_cases d : p ∣ t
  · exact ⟨p,hp,le_rfl,d⟩
  have pg : p ∣ g := (hp.dvd_mul.mp (show p ∣ g*t by
    rw [← eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right p q) 2)).resolve_right d
  obtain ⟨w,rfl⟩ := pg
  have eq' : 2*q = w*t := Nat.eq_of_mul_eq_mul_left hp.pos (by
    calc
      p*(2*q) = 2*(p*q) := by ring
      _ = p*w*t := eq
      _ = p*(w*t) := by ring)
  have qt : q ∣ t := (hq.dvd_mul.mp (show q ∣ w*t by
    rw [← eq']
    exact dvd_mul_left q 2)).resolve_left (fun h => miss (mul_dvd_mul_left p h))
  exact ⟨q,hq,le,qt⟩

/-- When a divides b and b divides n strictly, both steps in this chain
    contribute, and one contains a prime at least p. -/
private theorem zChain {p q a b n : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
    (eq : n = 2*(p*q)) (pb : 0 < b) (bn : b < n) (ne : a ≠ b)
    (ab : a ∣ b) (d : b ∣ n) (miss : ¬ p*q ∣ a) : (2*p)*a ≤ n := by
  obtain ⟨u,rfl⟩ := ab
  obtain ⟨v,rfl⟩ := d
  have u2 : 2 ≤ u := by
    by_contra! lt
    interval_cases u <;> simp_all
  have v2 : 2 ≤ v := by
    by_contra! lt
    interval_cases v <;> simp_all
  obtain ⟨l,hl,pl,div⟩ := zMissing hp hq le
    (show 2*(p*q) = a*(u*v) by rw [← eq,mul_assoc]) miss
  have big : 2*p ≤ u*v := by
    rcases hl.dvd_mul.mp div with h | h
    · rw [mul_comm 2]
      exact Nat.mul_le_mul (pl.trans (Nat.le_of_dvd (by omega) h)) v2
    · exact Nat.mul_le_mul u2 (pl.trans (Nat.le_of_dvd (by omega) h))
  rw [mul_comm (2*p),mul_assoc a]
  exact Nat.mul_le_mul_left a big

private theorem zSide {p q a b n : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
    (eq : n = 2*(p*q)) (pa : 0 < a) (pb : 0 < b) (bn : b < n)
    (ne : a ≠ b) (miss : ¬ p*q ∣ a) :
    2*p * (a.gcd b * a.gcd n * b.gcd n) ≤ a*b*n := by
  have edge : p * a.gcd n ≤ n := by
    obtain ⟨t,ht⟩ := Nat.gcd_dvd_right a n
    obtain ⟨l,_,pl,dl⟩ := zMissing hp hq le (eq.symm.trans ht)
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
      have key := zChain hp hq le eq pb bn ne hab hbn miss
      rw [ab,d,Nat.gcd_eq_left (hab.trans hbn)]
      calc
        2*p * (a*a*b) = a*b*(2*p*a) := by ring
        _ ≤ a*b*n := Nat.mul_le_mul_left _ key
    · have small := zDouble pb (Nat.gcd_dvd_left b n) d
      rw [ab]
      calc
        2*p * (a * a.gcd n * b.gcd n) = a * (2*b.gcd n) * (p*a.gcd n) := by ring
        _ ≤ a*b*n := Nat.mul_le_mul (Nat.mul_le_mul_left _ small) edge
  · have small := zDouble pa (Nat.gcd_dvd_left a b) ab
    have bb := Nat.le_of_dvd pb (Nat.gcd_dvd_left b n)
    calc
      2*p * (a.gcd b * a.gcd n * b.gcd n) = (2*a.gcd b) * b.gcd n * (p*a.gcd n) := by ring
      _ ≤ a*b*n := Nat.mul_le_mul (Nat.mul_le_mul small bb) edge

private theorem zRaw {p q a b n : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
    (eq : n = 2*(p*q)) (pa : 0 < a) (pb : 0 < b) (an : a < n) (bn : b < n)
    (ne : a ≠ b) : 2*p * (a.gcd b * a.gcd n * b.gcd n) ≤ a*b*n := by
  have one (x : ℕ) (px : 0 < x) (xn : x < n) (d : p*q ∣ x) : p*q = x := by
    by_contra e
    exact (not_le_of_gt xn) (eq.trans_le (zDouble px d e))
  by_cases d : p*q ∣ a
  · have miss : ¬ p*q ∣ b := fun h => ne ((one a pa an d).symm.trans (one b pb bn h))
    have side := zSide hp hq le eq pb pa an ne.symm miss
    rw [Nat.gcd_comm b a,mul_comm b a] at side
    exact le_trans (by ring_nf; exact le_rfl) side
  · exact zSide hp hq le eq pa pb bn ne d

private theorem zKernel (i j : ℕ) : Arrival.kernel 1 i j =
    (Nat.gcd (i+1) (j+1) : ℝ)^2 / ((↑(i+1 : ℕ) : ℝ) * ↑(j+1 : ℕ)) := by
  simp only [Arrival.kernel, Atlas.powN, Arrival.geom, mul_one, Real.rpow_neg_one,
    Real.rpow_two, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem zReal {p a b n : ℕ} (pp : 0 < p)
    (pa : 0 < a) (pb : 0 < b) (pn : 0 < n)
    (key : 2*p * (a.gcd b * a.gcd n * b.gcd n) ≤ a*b*n) :
    ((a.gcd b : ℝ)^2 / ((a:ℝ)*b)) *
      (((a.gcd n : ℝ)^2 / ((a:ℝ)*n)) * ((b.gcd n : ℝ)^2 / ((b:ℝ)*n))) ≤
        1/(4*(p:ℝ)^2) := by
  have realKey : 2*(p:ℝ) * ((a.gcd b : ℝ) * a.gcd n * b.gcd n) ≤ (a:ℝ)*b*n := by
    exact_mod_cast key
  have square := pow_le_pow_left₀ (by positivity) realKey 2
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [square]

/-- Every triangle ending at 2pq has product at most 1/(2p)². The proof
    treats p=q as well and needs only primality and p≤q. -/
theorem zTriangle {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : 3 ≤ p) (le : p ≤ q)
    (hi : i < 2*(p*q)-1) (hj : j < 2*(p*q)-1) (ne : i ≠ j) :
    Arrival.kernel 1 i j * (Arrival.kernel 1 i (2*(p*q)-1) * Arrival.kernel 1 j (2*(p*q)-1)) ≤
      1/(4*(p:ℝ)^2) := by
  have pp : 0 < p := by omega
  have pn : 0 < 2*(p*q) := by omega
  rw [zKernel, zKernel i (2*(p*q)-1), zKernel j (2*(p*q)-1), Nat.sub_add_cancel pn]
  apply zReal pp (Nat.succ_pos i) (Nat.succ_pos j) pn
  exact zRaw hp hq le rfl (Nat.succ_pos i) (Nat.succ_pos j) (by omega) (by omega) (by omega)

#print axioms zTriangle
end Pairing.Work.Growth
