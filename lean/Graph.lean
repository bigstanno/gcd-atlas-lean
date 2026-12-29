import Shuffle
import FinitePair
noncomputable section
namespace Pairing.Board
set_option maxHeartbeats 3200000
variable {p q : ℕ} {d a k E S D M : ℝ}
def m (p q : ℕ) := 2*(p*q)-1
def kernel (a : ℝ) (i j : ℕ) := (((Nat.gcd i j : ℝ)^2)/((i:ℝ)*j))^a
def W (p q : ℕ) (a : ℝ) (i j : Fin (m p q)) := kernel a (i.val+1) (j.val+1)
def b (p q : ℕ) (a : ℝ) (i : Fin (m p q)) :=
  ((2:ℝ)*p)^a*kernel a (i.val+1) (2*(p*q))
def f (p q : ℕ) (a : ℝ) (i j : Fin (m p q)) := b p q a i * b p q a j
def A (p q : ℕ) (a : ℝ) := score (W p q a) (f p q a)
def Y (p q : ℕ) (a : ℝ) := shuffled (W p q a) (f p q a) 1
def F (p q : ℕ) (a : ℝ) := total (W p q a)/(m p q:ℝ)
def Z (p q : ℕ) (a : ℝ) := total (f p q a)
def x (p q : ℕ) (a k E S : ℝ) := Y p q a/(k*E*S)
def e (p q : ℕ) (a E : ℝ) := F p q a/E
def z (p q : ℕ) (a S : ℝ) := Z p q a/(2*(p:ℝ)^a*S)
theorem response (pp : 2≤p) (pq : p<q) (a : ℝ) (hk : 0<k) (he : 0<E) (hs : 0<S) :
    A p q a = (ratio a p q k-k/p*scale a p) * x p q a k E S / (e p q a E*z p q a S) := by
  have p0 : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have g : 1≤2*(p*q) := by have : 0<p*q := Nat.mul_pos (by omega) (by omega); omega
  have ml : 2≤m p q := by unfold m; have := Nat.le_mul_of_pos_right p (by omega : 0<q); omega
  have l : (m p q:ℝ)-1 = 2*((p:ℝ)*q-1) := by
    rw [m,Nat.cast_sub g]; push_cast;ring
  rw [A,observed ml,l,ratio,scale,Real.rpow_sub p0,Real.rpow_one,x,e,z,Y,F,Z]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  <;> ring
#print axioms response
end Pairing.Board
