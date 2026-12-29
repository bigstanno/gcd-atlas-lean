import ARPopulation

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

private theorem arP1319 : Nat.Prime 1319 := by decide
private theorem arP1321 : Nat.Prime 1321 := by decide

/-- Split the three prime factors without enumerating a range through n. -/
theorem arDivs : (3484798:ℕ).divisors = {1,2,1319,1321,2638,2642,1742399,3484798} := by
  ext d
  rw [Nat.mem_divisors]
  constructor
  · intro hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (show d ∣ 2*(1319*1321) from hd.1)
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hy
    rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl|rfl <;>
      rcases (Nat.dvd_prime arP1319).mp hu with rfl|rfl <;>
      rcases (Nat.dvd_prime arP1321).mp hv with rfl|rfl <;> decide
  · intro hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem arJOne {a : ℝ} (ha : 0 < a) : afJ a 1 = 1 := by
  simpa using afJSum ha (by decide : 0 < 1)

private theorem arJPrime {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 < a) :
    afJ a p = (p:ℝ)^(2*a)-1 := by
  have h := afJSum ha hp.pos
  rw [hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton,arJOne ha] at h
  linarith only [h]

/-- Inclusion-exclusion for the product of two distinct primes. -/
private theorem arJPair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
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
    arJOne ha,arJPrime hp ha,arJPrime hq ha] at h
  linarith only [h]

/-- An integer power comparison encloses each real power. -/
private theorem arRootBox {d k : ℕ} {a x y : ℝ} (hk : k ≠ 0) (eq : 2*a*(k:ℝ) = 3)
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
private def arJBox (d : ℕ) (l h : ℝ) :=
  l/1000000 ≤ afJ (3/8) d ∧ afJ (3/8) d ≤ (l+1)/1000000 ∧
  (h-1)/1000000 ≤ afJ (3/4) d ∧ afJ (3/4) d ≤ h/1000000

private theorem arLRoot2 :
    (1681792830507429086:ℝ)/10^18 ≤ (↑(2:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(2:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 1681792830507429087/10^18 :=
  arRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arHRoot2 :
    (2828427124746190097:ℝ)/10^18 ≤ (↑(2:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(2:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 2828427124746190098/10^18 :=
  arRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arLRoot1319 :
    (218868668898427318319:ℝ)/10^18 ≤ (↑(1319:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(1319:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 218868668898427318320/10^18 :=
  arRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arHRoot1319 :
    (47903494225369405718178:ℝ)/10^18 ≤ (↑(1319:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(1319:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 47903494225369405718179/10^18 :=
  arRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arLRoot1321 :
    (219117524711079343714:ℝ)/10^18 ≤ (↑(1321:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(1321:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 219117524711079343715/10^18 :=
  arRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arHRoot1321 :
    (48012489635510466830062:ℝ)/10^18 ≤ (↑(1321:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(1321:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 48012489635510466830063/10^18 :=
  arRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arLRoot2638 :
    (368091758176079390853:ℝ)/10^18 ≤ (↑(2638:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(2638:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 368091758176079390854/10^18 :=
  arRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arHRoot2638 :
    (135491542437157309084627:ℝ)/10^18 ≤ (↑(2638:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(2638:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 135491542437157309084628/10^18 :=
  arRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arLRoot2642 :
    (368510282097627667124:ℝ)/10^18 ≤ (↑(2642:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(2642:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 368510282097627667125/10^18 :=
  arRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arHRoot2642 :
    (135799828011673122295352:ℝ)/10^18 ≤ (↑(2642:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(2642:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 135799828011673122295353/10^18 :=
  arRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arLRoot1742399 :
    (47957960965832190924139:ℝ)/10^18 ≤ (↑(1742399:ℕ):ℝ)^(2*(3/8:ℝ)) ∧
    (↑(1742399:ℕ):ℝ)^(2*(3/8:ℝ)) ≤ 47957960965832190924140/10^18 :=
  arRootBox (k:=4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arHRoot1742399 :
    (2299966020000284090936265206:ℝ)/10^18 ≤ (↑(1742399:ℕ):ℝ)^(2*(3/4:ℝ)) ∧
    (↑(1742399:ℕ):ℝ)^(2*(3/4:ℝ)) ≤ 2299966020000284090936265207/10^18 :=
  arRootBox (k:=2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem arJBox1 : arJBox 1 1000000 1000000 := by
  unfold arJBox
  rw [arJOne (by norm_num : (0:ℝ)<3/8),arJOne (by norm_num : (0:ℝ)<3/4)]
  norm_num

private theorem arJBox2 : arJBox 2 681792 1828428 := by
  unfold arJBox
  rw [arJPrime Nat.prime_two (by norm_num : (0:ℝ)<3/8),
    arJPrime Nat.prime_two (by norm_num : (0:ℝ)<3/4)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [arLRoot2.1]
  · linarith only [arLRoot2.2]
  · linarith only [arHRoot2.1]
  · linarith only [arHRoot2.2]

private theorem arJBox1319 : arJBox 1319 217868668 47902494226 := by
  unfold arJBox
  rw [arJPrime arP1319 (by norm_num : (0:ℝ)<3/8),
    arJPrime arP1319 (by norm_num : (0:ℝ)<3/4)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [arLRoot1319.1]
  · linarith only [arLRoot1319.2]
  · linarith only [arHRoot1319.1]
  · linarith only [arHRoot1319.2]

private theorem arJBox1321 : arJBox 1321 218117524 48011489636 := by
  unfold arJBox
  rw [arJPrime arP1321 (by norm_num : (0:ℝ)<3/8),
    arJPrime arP1321 (by norm_num : (0:ℝ)<3/4)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [arLRoot1321.1]
  · linarith only [arLRoot1321.2]
  · linarith only [arHRoot1321.1]
  · linarith only [arHRoot1321.2]

private theorem arJBox2638 : arJBox 2638 148541296 87586219785 := by
  change arJBox (2*1319) _ _
  unfold arJBox
  rw [arJPair Nat.prime_two arP1319 (by decide) (by norm_num : (0:ℝ)<3/8),
    arJPair Nat.prime_two arP1319 (by decide) (by norm_num : (0:ℝ)<3/4)]
  rw [show (2*1319:ℕ)=2638 by decide]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [arLRoot2638.1,arLRoot2.2,arLRoot1319.2]
  · linarith only [arLRoot2638.2,arLRoot2.1,arLRoot1319.1]
  · linarith only [arHRoot2638.1,arHRoot2.2,arHRoot1319.2]
  · linarith only [arHRoot2638.2,arHRoot2.1,arHRoot1319.1]

private theorem arJBox2642 : arJBox 2642 148710964 87785509950 := by
  change arJBox (2*1321) _ _
  unfold arJBox
  rw [arJPair Nat.prime_two arP1321 (by decide) (by norm_num : (0:ℝ)<3/8),
    arJPair Nat.prime_two arP1321 (by decide) (by norm_num : (0:ℝ)<3/4)]
  rw [show (2*1321:ℕ)=2642 by decide]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [arLRoot2642.1,arLRoot2.2,arLRoot1321.2]
  · linarith only [arLRoot2642.2,arLRoot2.1,arLRoot1321.1]
  · linarith only [arHRoot2642.1,arHRoot2.2,arHRoot1321.2]
  · linarith only [arHRoot2642.2,arHRoot2.1,arHRoot1321.1]

private theorem arJBox1742399 : arJBox 1742399 47520974772 2299870105016424 := by
  change arJBox (1319*1321) _ _
  unfold arJBox
  rw [arJPair arP1319 arP1321 (by decide) (by norm_num : (0:ℝ)<3/8),
    arJPair arP1319 arP1321 (by decide) (by norm_num : (0:ℝ)<3/4)]
  rw [show (1319*1321:ℕ)=1742399 by decide]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [arLRoot1742399.1,arLRoot1319.2,arLRoot1321.2]
  · linarith only [arLRoot1742399.2,arLRoot1319.1,arLRoot1321.1]
  · linarith only [arHRoot1742399.1,arHRoot1319.2,arHRoot1321.2]
  · linarith only [arHRoot1742399.2,arHRoot1319.1,arHRoot1321.1]

theorem arJLo1 : (1000000:ℝ)/1000000 ≤ afJ (3/8) 1 := arJBox1.1
theorem arJHi1 : afJ (3/4) 1 ≤ (1000000:ℝ)/1000000 := arJBox1.2.2.2

theorem arJLo2 : (681792:ℝ)/1000000 ≤ afJ (3/8) 2 := arJBox2.1
theorem arJHi2 : afJ (3/4) 2 ≤ (1828428:ℝ)/1000000 := arJBox2.2.2.2

theorem arJLo1319 : (217868668:ℝ)/1000000 ≤ afJ (3/8) 1319 := arJBox1319.1
theorem arJHi1319 : afJ (3/4) 1319 ≤ (47902494226:ℝ)/1000000 := arJBox1319.2.2.2

theorem arJLo1321 : (218117524:ℝ)/1000000 ≤ afJ (3/8) 1321 := arJBox1321.1
theorem arJHi1321 : afJ (3/4) 1321 ≤ (48011489636:ℝ)/1000000 := arJBox1321.2.2.2

theorem arJLo2638 : (148541296:ℝ)/1000000 ≤ afJ (3/8) 2638 := arJBox2638.1
theorem arJHi2638 : afJ (3/4) 2638 ≤ (87586219785:ℝ)/1000000 := arJBox2638.2.2.2

theorem arJLo2642 : (148710964:ℝ)/1000000 ≤ afJ (3/8) 2642 := arJBox2642.1
theorem arJHi2642 : afJ (3/4) 2642 ≤ (87785509950:ℝ)/1000000 := arJBox2642.2.2.2

theorem arJLo1742399 : (47520974772:ℝ)/1000000 ≤ afJ (3/8) 1742399 := arJBox1742399.1
theorem arJHi1742399 : afJ (3/4) 1742399 ≤ (2299870105016424:ℝ)/1000000 := arJBox1742399.2.2.2

#print axioms arDivs
#print axioms arJLo1
#print axioms arJHi1
#print axioms arJLo2
#print axioms arJHi2
#print axioms arJLo1319
#print axioms arJHi1319
#print axioms arJLo1321
#print axioms arJHi1321
#print axioms arJLo2638
#print axioms arJHi2638
#print axioms arJLo2642
#print axioms arJHi2642
#print axioms arJLo1742399
#print axioms arJHi1742399
end Pairing.Work.Growth
