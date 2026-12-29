import Incoming
open Atlas Filter Set
open scoped Topology
noncomputable section
namespace Arrival
def scaled (s : ℝ) (q i : ℕ) := size (M q)^s * v s q i
def link (s : ℝ) (q i : ℕ) := scaled s q i * powN i s
lemma member (q : ℕ) : q ∈ Finset.range (M q) := by simp [M]; omega
lemma co {q i : ℕ} (hp : Nat.Prime (q+1)) (hi : i < M q) (ne : i ≠ q) :
    (q+1).Coprime (i+1) := by
  apply hp.coprime_iff_not_dvd.2
  rintro ⟨d,hd⟩
  unfold M at hi
  have : d ≤ 1 := by
    by_contra! h
    nlinarith
  interval_cases d <;> simp_all

lemma geomOne (s : ℝ) {q i : ℕ} (hp : Nat.Prime (q+1)) (hi : i < M q) (ne : i ≠ q) :
    geom s q i = 1 := by simp [geom,(co hp hi ne).gcd_eq_one]

lemma geomIncoming (s : ℝ) {q i : ℕ} (hp : Nat.Prime (q+1)) (hi : i < M q) (ne : i ≠ q) :
    geom s i (M q) = par s i := by
  unfold geom
  rw [show M q+1=2*(q+1) by unfold M; omega,(co hp hi ne).gcd_mul_right_cancel_right 2]
  unfold par
  split
  · next h =>
    have t : (i+1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    simp [t.gcd_eq_one]
  · next h => simp [Nat.gcd_eq_right (show 2 ∣ i+1 by omega),weight]

lemma scaledEq (s : ℝ) (q i : ℕ) : scaled s q i = powN i s * geom s i (M q) := by
  unfold scaled v kernel
  linear_combination (powN i s * geom s i (M q)) * (cancel s (M q))
lemma mainWeight (s : ℝ) (q : ℕ) : scaled s q q = size q^s := by
  rw [scaledEq,geom,Nat.gcd_eq_left (show q+1 ∣ M q+1 from ⟨2,by unfold M; omega⟩),castSize]
  change size q ^ (-s) * _ = _
  rw [← Real.rpow_add (sizePos q),show -s+2*s=s by ring]
lemma ordinary (s : ℝ) {q i : ℕ} (hp : Nat.Prime (q+1)) (hi : i < M q) (ne : i ≠ q) :
    scaled s q i = base s i := by rw [scaledEq,geomIncoming s hp hi ne,base,mul_comm]
lemma linkEq (s : ℝ) {q i : ℕ} (hp : Nat.Prime (q+1)) (hi : i < M q) (ne : i ≠ q) :
    link s q i = w s i := by rw [link,ordinary s hp hi ne,base,mul_assoc,← sq,square,w]
lemma linkSelf (s : ℝ) (q : ℕ) : link s q q = 1 := by rw [link,mainWeight,mul_comm,cancel]

lemma diagonal (s : ℝ) (i : ℕ) : full s (i,i) = diag s i := by
  simp only [full,w,geom,Nat.gcd_self,castSize,diag,base,mul_pow,square]
  linear_combination (par s i ^ 2 * powN i (2*s)) * (cancel (2*s) i)

lemma off (s : ℝ) (q : ℕ) : quad s (M q) (w s) =
    (∑ i ∈ Finset.range (M q), ∑ j ∈ Finset.range (M q), full s (i,j)) - sumTo (diag s) q := by
  unfold quad sumTo
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  conv_rhs => rhs; rw [← Finset.sum_ite_eq_of_mem _ i (fun _ => diag s i) hi]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i=j
  · subst j; simp [diagonal]
  · simp [e,full]

lemma replaceSum {q : ℕ} {x y : ℕ → ℝ} (h : ∀ i, i < M q → i ≠ q → x i = y i) :
    sumTo x q = sumTo y q + (x q-y q) := by
  have eq : ∑ i ∈ Finset.range (M q), (x i - y i) =
      ∑ i ∈ Finset.range (M q), if i=q then (x q-y q) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases e : i=q
    · simp [e]
    · simp [e,h i (Finset.mem_range.mp hi) e]
  rw [Finset.sum_sub_distrib] at eq
  simp only [Finset.sum_ite_eq',member,ite_true] at eq
  unfold sumTo; linarith

lemma correction (s : ℝ) {q : ℕ} (hp : Nat.Prime (q+1)) :
    quad s (M q) (link s q) = quad s (M q) (w s) +
      2*(1-w s q)*(sumTo (w s) q - w s q) := by
  let a (i : ℕ) := if i=q then 0 else (1-w s q)*w s i
  have sum : sumTo a q = (1-w s q)*(sumTo (w s) q - w s q) := by
    rw [replaceSum (y:=fun i => (1-w s q)*w s i) (by intro i _ e; simp [a,e])]
    simp only [sumTo,← Finset.mul_sum,a,ite_true]
    ring
  let crossTerm (i j : ℕ) := if i=q then a j else 0
  have t : (∑ i ∈ Finset.range (M q), ∑ j ∈ Finset.range (M q), crossTerm i j) = sumTo a q := by
    rw [Finset.sum_comm]
    simp [crossTerm,Finset.mem_range.mp (member q),sumTo]
  have t' : (∑ i ∈ Finset.range (M q), ∑ j ∈ Finset.range (M q), crossTerm j i) = sumTo a q :=
    (Finset.sum_comm).trans t
  rw [show 2*(1-w s q)*(sumTo (w s) q - w s q) = sumTo a q + sumTo a q by rw [sum]; ring]
  conv_rhs => rhs; lhs; rw [← t]
  conv_rhs => rhs; rhs; rw [← t']
  unfold quad
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hi hj
  by_cases ei : i=q
  · subst i
    by_cases ej : j=q
    · subst j; simp [crossTerm,a]
    · simp [crossTerm,a,ej,Ne.symm ej,linkSelf,linkEq s hp hj ej,geomOne s hp hj ej]; ring
  by_cases ej : j=q
  · subst j
    have g : geom s i q = 1 := by rw [show geom s i q = geom s q i by unfold geom; rw [Nat.gcd_comm],geomOne s hp hi ei]
    simp [crossTerm,a,ei,g,linkSelf,linkEq s hp hi ei]; ring
  simp [crossTerm,ei,ej,linkEq s hp hi ei,linkEq s hp hj ej]

lemma oldq {q : ℕ} (hp : Nat.Prime (q+1)) (large : 2 ≤ q) (s : ℝ) :
    base s q = powN q s ∧ w s q = powN q (2*s) := by
  have h : q%2=0 := by have := hp.eq_two_or_odd; omega
  simp [base,w,par,h]

lemma crossIdentity (s : ℝ) {q : ℕ} (hp : Nat.Prime (q+1)) (large : 2 ≤ q) :
    cross (M q) (scaled s q) =
    (sumTo (base s) q)^2 - sumTo (diag s) q +
    2*(size q^s - powN q s)*(sumTo (base s) q - powN q s) := by
  have a := replaceSum (x:=scaled s q) (y:=base s) (q:=q) (fun _ hi ne => ordinary s hp hi ne)
  have b := replaceSum (x:=fun i => (scaled s q i)^2) (y:=diag s) (q:=q)
    (fun _ hi ne => by rw [ordinary s hp hi ne,diag])
  change sumTo (scaled s q) q ^ 2 - sumTo (fun i => (scaled s q i)^2) q = _
  rw [a,b,mainWeight,show diag s q = (base s q)^2 by rfl,(oldq hp large s).1]; ring

def norm (s : ℝ) (q : ℕ) := (size (M q)^s)^2
lemma normQ (s : ℝ) (q : ℕ) :
    norm s q * Q s q = quad s (M q) (link s q) := by
  unfold norm Q quad
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold link scaled
  split <;> ring
lemma normE (s : ℝ) (q : ℕ) :
    norm s q * E s q = edges s (M q) / M q * (cross (M q) (scaled s q) / (2*(q:ℝ))) := by
  have h : cross (M q) (scaled s q) = norm s q * cross (M q) (v s q) := by
    simp only [cross,scaled,mul_pow,← Finset.mul_sum,norm]
    ring
  rw [h,E]; ring

instance : NeBot along := by
  rw [along,← frequently_iff_neBot,frequently_atTop]
  intro n
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (n+1)
  exact ⟨p-1, by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]⟩
lemma primes : ∀ᶠ q in along, Nat.Prime (q+1) ∧ 2 ≤ q := by
  apply Eventually.and
  · exact (show ∀ᶠ q in 𝓟 {q : ℕ | Nat.Prime (q+1)}, Nat.Prime (q+1) from
      eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
  · exact (eventually_ge_atTop 2).filter_mono inf_le_left
end Arrival
