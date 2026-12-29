import ARPopulation

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

private theorem aswP1321 : Nat.Prime 1321 := by decide
private theorem aswP1327 : Nat.Prime 1327 := by decide

/-- Split the three prime factors without enumerating a range through n. -/
theorem aswDivs : (3505934:ℕ).divisors = {1,2,1321,1327,2642,2654,1752967,3505934} := by
  ext d
  rw [Nat.mem_divisors]
  constructor
  · intro hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (show d ∣ 2*(1321*1327) from hd.1)
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hy
    rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl|rfl <;>
      rcases (Nat.dvd_prime aswP1321).mp hu with rfl|rfl <;>
      rcases (Nat.dvd_prime aswP1327).mp hv with rfl|rfl <;> decide
  · intro hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem aswJOne {a : ℝ} (ha : 0 < a) : afJ a 1 = 1 := by
  simpa using afJSum ha (by decide : 0 < 1)

private theorem aswJPrime {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 < a) :
    afJ a p = (p:ℝ)^(2*a)-1 := by
  have h := afJSum ha hp.pos
  rw [hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton,aswJOne ha] at h
  linarith only [h]

/-- Inclusion-exclusion for the product of two distinct primes. -/
private theorem aswJPair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    {a : ℝ} (ha : 0 < a) :
    afJ a (p*q) = (↑(p*q:ℕ):ℝ)^(2*a) + 1 - (p:ℝ)^(2*a) - (q:ℝ)^(2*a) := by
  have ds : (p*q).divisors = {1,p,q,p*q} := by
    ext d
    rw [Nat.mem_divisors]
    constructor
    · intro hd
      obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd.1
      rcases (Nat.dvd_prime hp).mp hx with rfl|rfl <;>
        rcases (Nat.dvd_prime hq).mp hy with rfl|rfl <;> simp
    · intro hd
      refine ⟨?_,(Nat.mul_pos hp.pos hq.pos).ne'⟩
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl <;> simp
  have u := hp.one_lt
  have v : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right u hq.pos
  have h := afJSum ha (Nat.mul_pos hp.pos hq.pos)
  rw [ds,sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    aswJOne ha,aswJPrime hp ha,aswJPrime hq ha] at h
  linarith only [h]

/-- An integer power comparison encloses each real power. -/
private theorem aswRootBox {d k : ℕ} {a x y : ℝ} (hk : k ≠ 0) (eq : 2*a*(k:ℝ) = 3)
    (lx : 0 ≤ x) (uy : 0 ≤ y) (l : x^k ≤ (d:ℝ)^3) (u : (d:ℝ)^3 ≤ y^k) :
    x ≤ (d:ℝ)^(2*a) ∧ (d:ℝ)^(2*a) ≤ y := by
  have h : ((d:ℝ)^(2*a))^k = (d:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),eq]
    norm_num
  have nn : 0 ≤ (d:ℝ)^(2*a) := by positivity
  exact ⟨(pow_le_pow_iff_left₀ lx nn hk).mp (l.trans_eq h.symm),
         (pow_le_pow_iff_left₀ nn uy hk).mp (h.trans_le u)⟩

/-- Every displayed numerator is certified in both directions to one unit
of its last place, even when the final use requires only one direction. -/
private def aswJBox (d : ℕ) (l h : ℝ) :=
  l/1000000 ≤ afJ (3/8) d ∧ afJ (3/8) d ≤ (l+1)/1000000 ∧
  (h-1)/1000000 ≤ afJ (3/4) d ∧ afJ (3/4) d ≤ h/1000000

private theorem aswLRoot2 :
    (1681792830507429086:ℝ)/10^18 ≤ (↑(2:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(2:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 1681792830507429087/10^18 :=
  aswRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswHRoot2 :
    (2828427124746190097:ℝ)/10^18 ≤ (↑(2:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(2:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 2828427124746190098/10^18 :=
  aswRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswLRoot1321 :
    (219117524711079343714:ℝ)/10^18 ≤ (↑(1321:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(1321:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 219117524711079343715/10^18 :=
  aswRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswHRoot1321 :
    (48012489635510466830062:ℝ)/10^18 ≤ (↑(1321:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(1321:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 48012489635510466830063/10^18 :=
  aswRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswLRoot1327 :
    (219863527813575425006:ℝ)/10^18 ≤ (↑(1327:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(1327:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 219863527813575425007/10^18 :=
  aswRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswHRoot1327 :
    (48339970862630854506819:ℝ)/10^18 ≤ (↑(1327:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(1327:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 48339970862630854506820/10^18 :=
  aswRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswLRoot2642 :
    (368510282097627667124:ℝ)/10^18 ≤ (↑(2642:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(2642:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 368510282097627667125/10^18 :=
  aswRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswHRoot2642 :
    (135799828011673122295352:ℝ)/10^18 ≤ (↑(2642:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(2642:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 135799828011673122295353/10^18 :=
  aswRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswLRoot2654 :
    (369764904766941875417:ℝ)/10^18 ≤ (↑(2654:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(2654:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 369764904766941875418/10^18 :=
  aswRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswHRoot2654 :
    (136726084797305594462515:ℝ)/10^18 ≤ (↑(2654:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(2654:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 136726084797305594462516/10^18 :=
  aswRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswLRoot1752967 :
    (48175951988756193779055:ℝ)/10^18 ≤ (↑(1752967:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(1752967:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 48175951988756193779056/10^18 :=
  aswRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswHRoot1752967 :
    (2320922350022941862531392674:ℝ)/10^18 ≤ (↑(1752967:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(1752967:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 2320922350022941862531392675/10^18 :=
  aswRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem aswJBox1 : aswJBox 1 1000000 1000000 := by
  unfold aswJBox
  rw [aswJOne (by norm_num : (0:ℝ)<3/8),aswJOne (by norm_num : (0:ℝ)<3/4)]
  norm_num

private theorem aswJBox2 : aswJBox 2 681792 1828428 := by
  unfold aswJBox
  rw [aswJPrime Nat.prime_two (by norm_num : (0:ℝ)<3/8),
    aswJPrime Nat.prime_two (by norm_num : (0:ℝ)<3/4)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [aswLRoot2.1]
  · linarith only [aswLRoot2.2]
  · linarith only [aswHRoot2.1]
  · linarith only [aswHRoot2.2]

private theorem aswJBox1321 : aswJBox 1321 218117524 48011489636 := by
  unfold aswJBox
  rw [aswJPrime aswP1321 (by norm_num : (0:ℝ)<3/8),
    aswJPrime aswP1321 (by norm_num : (0:ℝ)<3/4)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [aswLRoot1321.1]
  · linarith only [aswLRoot1321.2]
  · linarith only [aswHRoot1321.1]
  · linarith only [aswHRoot1321.2]

private theorem aswJBox1327 : aswJBox 1327 218863527 48338970863 := by
  unfold aswJBox
  rw [aswJPrime aswP1327 (by norm_num : (0:ℝ)<3/8),
    aswJPrime aswP1327 (by norm_num : (0:ℝ)<3/4)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [aswLRoot1327.1]
  · linarith only [aswLRoot1327.2]
  · linarith only [aswHRoot1327.1]
  · linarith only [aswHRoot1327.2]

private theorem aswJBox2642 : aswJBox 2642 148710964 87785509950 := by
  change aswJBox (2*1321) _ _
  unfold aswJBox
  rw [aswJPair Nat.prime_two aswP1321 (by decide) (by norm_num : (0:ℝ)<3/8),
    aswJPair Nat.prime_two aswP1321 (by decide) (by norm_num : (0:ℝ)<3/4)]
  rw [show (2*1321:ℕ)=2642 by decide]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [aswLRoot2642.1,aswLRoot2.2,aswLRoot1321.2]
  · linarith only [aswLRoot2642.2,aswLRoot2.1,aswLRoot1321.1]
  · linarith only [aswHRoot2642.1,aswHRoot2.2,aswHRoot1321.2]
  · linarith only [aswHRoot2642.2,aswHRoot2.1,aswHRoot1321.1]

private theorem aswJBox2654 : aswJBox 2654 149219584 88384285508 := by
  change aswJBox (2*1327) _ _
  unfold aswJBox
  rw [aswJPair Nat.prime_two aswP1327 (by decide) (by norm_num : (0:ℝ)<3/8),
    aswJPair Nat.prime_two aswP1327 (by decide) (by norm_num : (0:ℝ)<3/4)]
  rw [show (2*1327:ℕ)=2654 by decide]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [aswLRoot2654.1,aswLRoot2.2,aswLRoot1327.2]
  · linarith only [aswLRoot2654.2,aswLRoot2.1,aswLRoot1327.1]
  · linarith only [aswHRoot2654.1,aswHRoot2.2,aswHRoot1327.2]
  · linarith only [aswHRoot2654.2,aswHRoot2.1,aswHRoot1327.1]

private theorem aswJBox1752967 : aswJBox 1752967 47737970936 2320825998562444 := by
  change aswJBox (1321*1327) _ _
  unfold aswJBox
  rw [aswJPair aswP1321 aswP1327 (by decide) (by norm_num : (0:ℝ)<3/8),
    aswJPair aswP1321 aswP1327 (by decide) (by norm_num : (0:ℝ)<3/4)]
  rw [show (1321*1327:ℕ)=1752967 by decide]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [aswLRoot1752967.1,aswLRoot1321.2,aswLRoot1327.2]
  · linarith only [aswLRoot1752967.2,aswLRoot1321.1,aswLRoot1327.1]
  · linarith only [aswHRoot1752967.1,aswHRoot1321.2,aswHRoot1327.2]
  · linarith only [aswHRoot1752967.2,aswHRoot1321.1,aswHRoot1327.1]

theorem aswJLo1 : (1000000:ℝ)/1000000 ≤ afJ (3/8) 1 := aswJBox1.1
theorem aswJHi1 : afJ (3/4) 1 ≤ (1000000:ℝ)/1000000 := aswJBox1.2.2.2

theorem aswJLo2 : (681792:ℝ)/1000000 ≤ afJ (3/8) 2 := aswJBox2.1
theorem aswJHi2 : afJ (3/4) 2 ≤ (1828428:ℝ)/1000000 := aswJBox2.2.2.2

theorem aswJLo1321 : (218117524:ℝ)/1000000 ≤ afJ (3/8) 1321 := aswJBox1321.1
theorem aswJHi1321 : afJ (3/4) 1321 ≤ (48011489636:ℝ)/1000000 := aswJBox1321.2.2.2

theorem aswJLo1327 : (218863527:ℝ)/1000000 ≤ afJ (3/8) 1327 := aswJBox1327.1
theorem aswJHi1327 : afJ (3/4) 1327 ≤ (48338970863:ℝ)/1000000 := aswJBox1327.2.2.2

theorem aswJLo2642 : (148710964:ℝ)/1000000 ≤ afJ (3/8) 2642 := aswJBox2642.1
theorem aswJHi2642 : afJ (3/4) 2642 ≤ (87785509950:ℝ)/1000000 := aswJBox2642.2.2.2

theorem aswJLo2654 : (149219584:ℝ)/1000000 ≤ afJ (3/8) 2654 := aswJBox2654.1
theorem aswJHi2654 : afJ (3/4) 2654 ≤ (88384285508:ℝ)/1000000 := aswJBox2654.2.2.2

theorem aswJLo1752967 : (47737970936:ℝ)/1000000 ≤ afJ (3/8) 1752967 := aswJBox1752967.1
theorem aswJHi1752967 : afJ (3/4) 1752967 ≤ (2320825998562444:ℝ)/1000000 := aswJBox1752967.2.2.2

#print axioms aswDivs
#print axioms aswJLo1
#print axioms aswJHi1
#print axioms aswJLo2
#print axioms aswJHi2
#print axioms aswJLo1321
#print axioms aswJHi1321
#print axioms aswJLo1327
#print axioms aswJHi1327
#print axioms aswJLo2642
#print axioms aswJHi2642
#print axioms aswJLo2654
#print axioms aswJHi2654
#print axioms aswJLo1752967
#print axioms aswJHi1752967
end Pairing.Work.Growth
