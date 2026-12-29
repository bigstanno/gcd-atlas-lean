import AtlasLaw
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Filter Set MeasureTheory
noncomputable section
namespace Pairing.Coef
set_option maxHeartbeats 2500000
variable {a : ℝ} {p : ℕ}
def base (a : ℝ) (p n : ℕ) := ((n+p:ℕ):ℝ)^(-a)
def integral (a : ℝ) (p : ℕ) := (p:ℝ)^(1-a)/(a-1)
def rest (a : ℝ) (p : ℕ) := ∑' n, base a p n
lemma smBase (ha : 1<a) (p : ℕ) : Summable (base a p) :=
  (summable_nat_add_iff p).2 (Real.summable_nat_rpow.mpr (by linarith : -a < -1))
lemma bounds (ha : 1<a) (hp : 1≤p) :
    0 ≤ rest a p - integral a p ∧ rest a p - integral a p ≤ (p:ℝ)^(-a) := by
  have hn : -a < -1 := by linarith
  have mp : (0:ℝ)<p := by positivity
  have anti : AntitoneOn (fun x : ℝ => x ^ (-a)) (Ici (p:ℝ)) :=
    fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le mp hx) h (by linarith)
  have nn : ∀ x ∈ Ioi (p:ℝ), 0 ≤ x ^ (-a) :=
    fun x hx => Real.rpow_nonneg (le_trans mp.le (le_of_lt hx)) _
  have eq : (∫ x : ℝ in Ioi (p:ℝ), x^(-a)) = integral a p := by
    rw [integral_Ioi_rpow_of_lt hn mp,show -a+1= -(a-1) by ring,neg_div_neg_eq,show -(a-1)=1-a by ring,integral]
  have upper := AntitoneOn.tsum_comp_add_le_integral p anti (integrableOn_Ioi_rpow_of_lt hn mp) nn
  have lower := AntitoneOn.integral_le_tsum_comp_add p anti (Real.summable_nat_rpow.mpr hn) nn
  rw [eq] at upper lower
  refine ⟨sub_nonneg.mpr lower,?_⟩
  rw [rest,(smBase ha p).tsum_eq_zero_add,show base a p 0=(p:ℝ)^(-a) by simp [base],
     show (fun n => base a p (n+1)) = fun n : ℕ => ((n+p+1:ℕ):ℝ)^(-a) by
       funext n;unfold base;rw [show n+1+p=n+p+1 by omega]]
  linarith only [upper]

def evenExtra (a : ℝ) := (2:ℝ)^a - (2:ℝ)^(-a)
lemma colSummable (ha : 1<a) : Summable (fun i => one i * colB i ^ a) := by
  apply Summable.of_nonneg_of_le _ _ ((smBase ha 1).mul_left ((4:ℝ)^a))
  · intro i
    exact mul_nonneg (colN.cp i) (Real.rpow_nonneg (colN.bp i).le _)
  intro i
  rw [one,one_mul,base,Nat.cast_add_one,Real.rpow_neg (by positivity : (0:ℝ)≤(i:ℝ)+1),← div_eq_mul_inv,
    ← Real.div_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (colN.bp i).le (div_le_div_of_nonneg_right (gu i) (jp i).le) (by linarith)
lemma splitTail (ha : 1<a) (hp : 1≤p) :
    Board.trunc p a (S a) = rest a (2*p) + evenExtra a * rest a p := by
  let h := fun n => one n * colB n ^ a
  let f := fun n => h (n+(2*p-1)) - base a (2*p) n
  have id (n : ℕ) : h (n+(2*p-1)) =
      ((Nat.gcd 2 (n+2*p):ℝ)^2 / ((n+2*p:ℕ):ℝ))^a := by
    have e : n+(2*p-1)+1=n+2*p := by omega
    dsimp [h,one,colB,g,j];rw [one_mul,e,← Nat.cast_add_one,e]
  have ev : HasSum (fun n => f (2*n)) (evenExtra a * rest a p) := by
    have z := (smBase (by linarith : 1<a) p).hasSum.mul_left (evenExtra a)
    apply z.congr_fun
    intro n
    dsimp only [f]
    rw [id,base,base,← mul_add,Nat.gcd_eq_left (dvd_mul_right _ _)]
    push_cast
    have pos : (0:ℝ)<(n:ℝ)+p := by positivity
    rw [show (2:ℝ)^2/(2*(n+p:ℝ))=2/((n:ℝ)+p) by field_simp,
        Real.div_rpow (by norm_num) pos.le,Real.mul_rpow (by norm_num) pos.le,
        evenExtra,Real.rpow_neg pos.le,div_eq_mul_inv]
    ring
  have od : HasSum (fun n => f (2*n+1)) 0 := by
    apply (hasSum_zero (α:=ℝ) (β:=ℕ)).congr_fun
    intro n
    have cop : Nat.gcd 2 (2*n+1+2*p) = 1 :=
      Nat.coprime_two_left.mpr ⟨n+p,by omega⟩
    dsimp only [f];rw [id,base,cop]
    simp [Real.rpow_neg (by positivity : (0:ℝ) ≤ (2:ℝ)*n+1+2*p),Real.inv_rpow (by positivity : (0:ℝ) ≤ (2:ℝ)*n+1+2*p)]
  have hsum : HasSum f (evenExtra a * rest a p + 0) := HasSum.even_add_odd ev od
  have bs := (smBase (by linarith : 1<a) (2*p)).hasSum.add hsum
  have whole : HasSum (fun n => h (n+(2*p-1))) (rest a (2*p) + (evenExtra a * rest a p + 0)) := by
    apply bs.congr_fun
    intro n
    simp [f]
  have fg : S a = (∑ i ∈ Finset.range (2*p-1),h i) + (rest a (2*p) + (evenExtra a * rest a p + 0)) := by
    rw [← whole.tsum_eq]
    exact ((colSummable ha).sum_add_tsum_nat_add _).symm
  rw [Board.trunc,fg,add_zero]
  dsimp [h,one,colB,g,j]
  simp

lemma S1 (ha : 1<a) : 1≤S a := by
  have h := (colSummable ha).le_tsum 0 (fun i _ => mul_nonneg (colN.cp i) (Real.rpow_nonneg (colN.bp i).le _))
  simpa [S,val,one,colB,g,j] using h

theorem sharpTail (h1 : 1<a) (hp : 1≤p) :
    0 ≤ Board.trunc p a (S a) - S a * D a * scale a p ∧
    Board.trunc p a (S a) - S a * D a * scale a p ≤ (2:ℝ)^a/(p:ℝ)^a := by
  have h2 : 0<S a := by linarith [S1 h1]
  have x := bounds h1 hp
  have y := bounds h1 (show 1≤2*p by omega)
  have v : 0≤evenExtra a := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have e : S a * D a * scale a p = integral a (2*p) + evenExtra a * integral a p := by
    rw [D,integral,integral,evenExtra,scale]
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity),show (2:ℝ)^(1-a)=2*2^(-a) by
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]]
    have : 0<a-1 := by linarith
    field_simp
    ring
  rw [splitTail h1 hp,e]
  constructor
  · linarith only [y.1,mul_nonneg v x.1]
  have hy := y.2
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at hy
  have b := mul_le_mul_of_nonneg_left x.2 v
  unfold evenExtra at b ⊢
  rw [Real.rpow_neg (by positivity : (0:ℝ)≤p)] at b hy
  rw [div_eq_mul_inv]
  linarith only [b,hy]
theorem parity (ha : 2≤a) (hu : a≤3) (hp : 1≤p) :
    0 ≤ Board.trunc p a (S a) - S a * D a * scale a p ∧
    Board.trunc p a (S a) - S a * D a * scale a p ≤ 8/(p:ℝ)^a := by
  have h := sharpTail (by linarith : 1<a) hp
  refine ⟨h.1,h.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hu using 1
  norm_num
#print axioms sharpTail
end Pairing.Coef
