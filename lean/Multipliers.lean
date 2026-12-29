import RowBound
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Work
open Coef Board Finset
set_option maxHeartbeats 3800000
variable {p q i j n : ℕ} {a : ℝ}

variable {k : ℕ}
def floorEdge (k : ℕ) := (1/(2*(k:ℝ)))^(4:ℕ)
def slopeK (k : ℕ) := floorEdge k ^ 3 / rowCap ^ 3
lemma onScale (hn : 0<n) (i j : ℕ) (a : ℝ) :
    kernel a (i*n) (j*n)=kernel a i j := by
  rw [kernel,kernel,Nat.gcd_mul_right]
  push_cast
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
lemma minEdge (hk : 3≤k) (hi : 0 < i) (hj : 0 < j) (e : i*j ≤ 2*k)
    (ha : 2≤a) (hu : a≤4) : floorEdge k ≤ kernel a i j := by
  have kp : 0<k := by omega
  have one : 1 ≤ (Nat.gcd i j:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left j hi
  rw [floorEdge,kernel,← Real.rpow_natCast]
  push_cast
  apply le_trans (Real.rpow_le_rpow_of_exponent_ge (by positivity : (0:ℝ)<1/(2*k))
    ((div_le_one (by positivity : (0:ℝ)<2*k)).mpr (by linarith [show (1:ℝ)≤k by exact_mod_cast kp])) hu)
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by exact_mod_cast e)
lemma termLower {r : ℕ} (g : Fin r → Fin r → ℝ) (nn : ∀ i j,0≤g i j) (i j : Fin r) :
    g i j ≤ ∑ k, ∑ l,g k l := by
  exact (single_le_sum (f:=g i) (fun _ _ => nn _ _) (mem_univ j)).trans
    (single_le_sum (f:=fun k => ∑ l,g k l) (fun _ _ => sum_nonneg fun _ _ => nn _ _) (mem_univ i))
lemma slopePos (hk : 3≤k) : 0<slopeK k := by
  have : 0<k := by omega
  have := capPos
  unfold slopeK floorEdge;positivity
theorem many (hk : 3≤k) (hn : 0<n) (ha : 2≤a) (hu : a≤4) :
    ((k:ℝ)*n-2) * slopeK k ≤ gain (k*n) a := by
  have u := Nat.mul_le_mul_right n hk
  have l : 2≤k*n-1 := by omega
  have pn : 0<k*n := by omega
  have mp : (0:ℝ)< ((k*n-1:ℕ):ℝ) := by positivity
  let x : Fin (k*n-1) := ⟨n-1,by omega⟩
  let y : Fin (k*n-1) := ⟨2*n-1,by omega⟩
  have ex : x.val+1=1*n := by simp [x,Nat.sub_add_cancel hn]
  have ey : y.val+1=2*n := by simp [y,Nat.sub_add_cancel (show 1≤2*n by omega)]
  have ne : x≠y := by omega
  let f := net (k*n) a
  let g := arms (k*n) a
  have cp : 0<floorEdge k := by
    have : 0<k := by omega
    unfold floorEdge;positivity
  have nf (i j : Fin (k*n-1)) : 0≤Board.off f i j := by unfold Board.off f net kernel;split <;> positivity
  have ng (i j : Fin (k*n-1)) : 0≤Board.off g i j := by unfold Board.off g arms leg kernel;split <;> positivity
  have e : floorEdge k ≤ Board.off f x y := by
    rw [Board.off,ite_eq_right ne];unfold f net
    rw [ex,ey,onScale hn];exact minEdge hk (by decide) (by decide) (by omega) ha hu
  have r : floorEdge k * floorEdge k ≤ Board.off g x y := by
    rw [Board.off,ite_eq_right ne];unfold g arms leg
    rw [ex,ey,onScale hn,onScale hn]
    exact mul_le_mul (minEdge hk (by omega) (by decide) (by omega) ha hu)
      (minEdge hk (by omega) (by decide) (by omega) ha hu) cp.le (by unfold kernel;positivity)
  have fp : 0<total f := cp.trans_le (e.trans (termLower _ nf x y))
  have gp : 0<total g := (mul_pos cp cp).trans_le (r.trans (termLower _ ng x y))
  have w : floorEdge k^3 ≤ shuffled f g 1 := by
    rw [show floorEdge k^3=floorEdge k*(floorEdge k*floorEdge k) by ring]
    apply (mul_le_mul e r (mul_nonneg cp.le cp.le) (nf x y)).trans
    exact termLower (fun i j => Board.off f i j * Board.off g i j) (fun i j => mul_nonneg (nf i j) (ng i j)) x y
  have b : total f/((k*n-1:ℕ):ℝ)*total g ≤ rowCap^3 := by
    rw [show rowCap^3 = rowCap*rowCap^2 by ring]
    apply mul_le_mul _ (armBound ha pn) gp.le capPos.le
    rw [div_le_iff₀ mp,mul_comm rowCap]
    exact netBound ha _
  have e2 : ((k*n-1:ℕ):ℝ)-1 = (k:ℝ)*n-2 := by rw [Nat.cast_sub (by omega)];push_cast;ring
  have pe : 0 ≤ (k:ℝ)*n-2 := by rw [← e2];exact sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤k*n-1))
  rw [gain,observed l,e2,slopeK,← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg pe (by linarith [show 0<floorEdge k ^ 3 by positivity])) (mul_le_mul_of_nonneg_left w pe)
    (mul_pos (div_pos fp mp) gp) b
#print axioms many

theorem two (hp : 0<p) (q : ℕ) (a : ℝ) : gain (2*(p*q)) a = A p q a := by
  let b0 := ((2:ℝ)*p)^a
  have bpos : 0<b0 := by unfold b0;positivity
  have arm : f p q a = fun i j => b0^2 * arms (2*(p*q)) a i j := by
    funext i j
    unfold f b arms leg b0 kernel
    rw [Nat.gcd_comm (i.val+1),Nat.gcd_comm (j.val+1),mul_comm ((i.val+1:ℕ):ℝ),mul_comm ((j.val+1:ℕ):ℝ)]
    ring
  have same {m : ℕ} (u v : Fin m → Fin m → ℝ) :
      score u v = score u (fun i j => b0^2 * v i j) := by
    have mul (s : Equiv.Perm (Fin m)) :
        shuffled u (fun i j => b0^2*v i j) s = b0^2*shuffled u v s := by
      unfold shuffled
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [Board.off]
      split_ifs <;> ring
    unfold score
    simp_rw [mul]
    rw [← mul_sum,mul_div_assoc (b0^2) (∑ i, shuffled u v i),mul_div_mul_left _ _ (by positivity : b0^2≠0)]
  rw [gain,A,arm]
  exact same _ _

theorem grows {ι : Type*} {l : Filter ι} {p q r : ι → ℕ} {a t : ι → ℝ}
    (hk : 3≤k) (hp : Tendsto (fun i => (p i:ℝ)) l atTop)
    (hq : ∀ᶠ i in l, 0<q i ∧ 0<r i)
    (ha : ∀ᶠ i in l, 2≤a i ∧ a i≤4)
    (ht : ∀ᶠ i in l, 0≤t i ∧ t i≤1) :
    Tendsto (fun i => t i*gain (k*(p i*q i)) (a i) + (1-t i)*gain (k*(p i*r i)) (a i)) l atTop := by
  have v : Tendsto (fun i => ((k:ℝ)*p i-2)*slopeK k) l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have kp : (0:ℝ)<k := by positivity
    filter_upwards [hp.eventually (eventually_ge_atTop ((b/slopeK k+2)/k))] with i hi
    rw [← div_le_iff₀ (slopePos hk),le_sub_iff_add_le,mul_comm]
    exact (div_le_iff₀ kp).mp hi
  refine tendsto_atTop_mono' l ?_ v
  filter_upwards [hp.eventually (eventually_gt_atTop 0),hq,ha,ht] with i u b e h
  have pi : 0<p i := by exact_mod_cast u
  have g (n : ℕ) (z : 0<n) : ((k:ℝ)*p i-2)*slopeK k ≤ gain (k*(p i*n)) (a i) := by
    apply le_trans _ (many hk (Nat.mul_pos pi z) e.1 e.2)
    exact mul_le_mul_of_nonneg_right (by gcongr; exact_mod_cast Nat.le_mul_of_pos_right (p i) z) (slopePos hk).le
  change ((k:ℝ)*p i-2)*slopeK k ≤ _
  linarith only [mul_le_mul_of_nonneg_left (g _ b.1) h.1,
    mul_le_mul_of_nonneg_left (g _ b.2) (sub_nonneg.mpr h.2)]
#print axioms two
#print axioms grows
end Pairing.Work
