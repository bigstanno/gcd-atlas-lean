import AUMass
import AUXMain
import AUOMain
noncomputable section
namespace Pairing.Work.Growth
open Finset Board Filter
open scoped Topology
set_option maxHeartbeats 3000000
variable {m n p q : ℕ} {a : ℝ}

theorem auObserved (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (le : p ≤ q) (ha : 1 ≤ a) :
    8 ≤ auS p q a ∧ auS p q a ≤ 8 + auErr ((2*p)^2) a := by
  obtain ⟨low,card⟩ := auMinimum hp hq pg le
  have b := auRemainder _ (fun k : Fin (2*(p*q)-1) × Fin (2*(p*q)-1) =>
    acDen (2*(p*q)-1) k.1 k.2 k.1 k.2)
    (fun a k => aeW a k * aeV a k) _ (show 0 < (2*p)^2 by positivity) low
    auObsDen (auMass hp hq).2 ha
  simpa only [card,Nat.cast_ofNat,auS,atObs,auErr] using b

theorem auTie (hn : 4 ≤ n) (tie : nScore a n = 1) :
    atObs n a = atNull n a := by
  let m := n-1
  obtain ⟨leg,edge⟩ := pWeightsPos a hn
  rw [pIdentity a hn,div_eq_iff edge.ne',one_mul,div_eq_iff leg.ne'] at tie
  unfold atObs atNull aeAvg aeW aeV
  rw [aeCard,aeSum (m:=m) (fun i j => Arrival.kernel a i j *
       (Arrival.kernel a i m * Arrival.kernel a j m)),
      aeSum (m:=m) (fun i j => Arrival.kernel a i j),
      aeSum (m:=m) (fun i j => Arrival.kernel a i m * Arrival.kernel a j m)]
  exact tie.trans (by ring)

def auRatio (p q : ℕ) (a : ℝ) : ℝ :=
  auS p q a / (4 * auU p q a * auV p q a) * (1 - 1 / (↑(2*(p*q):ℕ):ℝ))

private theorem auPow (hp : 0 < p) (a : ℝ) :
    ((↑((2*p)^2:ℕ)):ℝ)^a = (2:ℝ)^a * (↑(2*p:ℕ):ℝ)^a * (p:ℝ)^a := by
  rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  push_cast
  ring

theorem auBalance (hp : p.Prime) (hq : q.Prime) (pg : 3 ≤ p) (lt : p < q)
    (ha : 2 ≤ a) (tie : nScore a (2*(p*q)) = 1) :
    auRatio p q a = (p:ℝ)^a / (8*p*q) := by
  let n := 2*(p*q)
  have hn : 4 ≤ n := by
    unfold n
    have := Nat.le_mul_of_pos_right p hq.pos
    omega
  have u : 1 ≤ auU p q a := (auoSharp hn (even_two_mul _) ha).1
  have v := (auIncoming hp hq pg lt (show 1 ≤ a by linarith)).1
  have nz : 0 < 4 * auU p q a * auV p q a :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have eq : 8 * (p:ℝ) * q = 4 * (n:ℝ) := by unfold n; push_cast; ring
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have t : (n:ℝ)-2 ≠ 0 := by linarith
  have o : (n:ℝ)-1 ≠ 0 := by linarith
  rw [auRatio,eq,div_mul_eq_mul_div,div_eq_div_iff nz.ne' (by positivity)]
  unfold auS auU auV
  rw [auPow hp.pos,auTie hn tie,atNull,aeAvg,aeCard,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,
    show (n:ℝ)-1-1 = (n:ℝ)-2 by ring]
  dsimp only [n] at pos o t ⊢
  field_simp

#print axioms auObserved
#print axioms auTie
#print axioms auBalance

end Pairing.Work.Growth
