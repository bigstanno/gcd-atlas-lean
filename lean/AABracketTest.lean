import ZExBounds
import AAEighteen

noncomputable section
namespace Pairing.Work.Growth
open Board Study03
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

private def aaTestN (w : Bool → ℕ → ℕ → ℕ) (u : Bool) :=
  Study03.count 17 fun i j => w u i j * (w u i 17 * w u j 17)
private def aaTestD (w : Bool → ℕ → ℕ → ℕ) (u : Bool) :=
  Study03.count 17 (w u) * Study03.count 17 (fun i j => w u i 17 * w u j 17)

/-- Bounds for 1000 times the score, with arbitrary integer kernel enclosures. -/
private theorem aaTest18 (w : Bool → ℕ → ℕ → ℕ) (x c : ℝ) (cp : 0 < c)
    (cert : ∀ i j, between (w false i j) (w true i j) (c * Arrival.kernel x i j))
    (d : ℕ) 
    (ok : 0 < aaTestD w false ∧ d*aaTestD w true < 272000*aaTestN w false ∧
      272000*aaTestN w true < (d+1)*aaTestD w false) :
    (d:ℝ) < 1000*nScore x 18 ∧ 1000*nScore x 18 < (d:ℝ)+1 := by
  let v := Arrival.kernel x
  let f := fun i j => v i 17 * v j 17
  let Q := pairs 17 (fun i j => v i j * f i j)
  let E := pairs 17 v * pairs 17 f
  have id : nScore x 18 = 272*Q/E := by
    rw [pIdentity x (by decide : 4 ≤ 18)]
    change (Study03.total (m:=17) (fun i j => v i j * f i j) /
      Study03.total (m:=17) (fun i j => f i j)) /
      (Study03.total (m:=17) (fun i j => v i j) / ((↑(17:ℕ):ℝ)*(↑(17:ℕ)-1))) = _
    rw [Study03.bridge (fun i j => v i j * f i j),Study03.bridge f,Study03.bridge v]
    unfold E Q
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have leg (i j : ℕ) :
      between (w false i 17 * w false j 17) (w true i 17 * w true j 17)
        (c^2*f i j) := by
    convert times (cert i 17) (cert j 17) using 1
    unfold f v
    ring
  have q : between (aaTestN w false) (aaTestN w true) (c^3*Q) := by
    unfold aaTestN Q
    apply pairB
    intro i j
    convert times (cert i j) (leg i j) using 1
    unfold v
    ring
  have e : between (aaTestD w false) (aaTestD w true) (c^3*E) := by
    have lo := pairB 17 (v:=v) c (cert)
    have hi := pairB 17 (v:=f)
      (f:=fun i j => w false i 17 * w false j 17)
      (g:=fun i j => w true i 17 * w true j 17) (c^2) leg
    unfold aaTestD E
    convert times lo hi using 1
    ring
  have ep : 0 < c^3*E := lt_of_lt_of_le (by exact_mod_cast ok.1) e.1
  have eq : 1000*nScore x 18 = (272000*(c^3*Q))/(c^3*E) := by
    rw [id,← mul_div_assoc,← mul_div_mul_left _ _ (pow_ne_zero 3 cp.ne')]
    ring
  rw [eq,lt_div_iff₀ ep,div_lt_iff₀ ep]
  constructor
  · have a : (d:ℝ)*aaTestD w true < 272000*(aaTestN w false:ℝ) := by exact_mod_cast ok.2.1
    exact (mul_le_mul_of_nonneg_left e.2 (by positivity)).trans_lt
      (a.trans_le (mul_le_mul_of_nonneg_left q.1 (by norm_num)))
  · have b : 272000*(aaTestN w true:ℝ) < ((d:ℝ)+1)*aaTestD w false := by exact_mod_cast ok.2.2
    exact (mul_le_mul_of_nonneg_left q.2 (by norm_num)).trans_lt
      (b.trans_le (mul_le_mul_of_nonneg_left e.1 (by positivity)))

/-- A fixed sum for indices 0 through 16 to avoid reducing mapped lists. -/
private def abAdd (f : ℕ → ℕ) : ℕ :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (f 0) (f 1)) (Nat.add (f 2) (f 3))) (Nat.add (Nat.add (f 4) (f 5)) (Nat.add (f 6) (f 7)))) (Nat.add (Nat.add (Nat.add (f 8) (f 9)) (Nat.add (f 10) (f 11))) (Nat.add (Nat.add (f 12) (f 13)) (Nat.add (f 14) (f 15))))) (f 16))

private theorem abAcc (f : ℕ → ℕ) : Study03.acc 17 f = abAdd f := by
  simp only [Study03.acc,abAdd, show List.range 17 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] by rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [Nat.add_eq, add_assoc]

private def abCell (f : ℕ → ℕ → ℕ) : ℕ :=
  abAdd fun i => abAdd fun j => if i = j then 0 else f i j

private theorem abCount (f : ℕ → ℕ → ℕ) : Study03.count 17 f = abCell f := by
  simp only [Study03.count,abAcc,abCell]


def aaVerify18 (w : Bool → ℕ → ℕ → ℕ) (d : ℕ) : Bool :=
  let N := fun u => abCell fun i j => w u i j * (w u i 17 * w u j 17)
  let D := fun u => abCell (w u) * abCell (fun i j => w u i 17 * w u j 17)
  Nat.blt 0 (D false) && Nat.blt (d*D true) (272000*N false) &&
    Nat.blt (272000*N true) ((d+1)*D false)

theorem aaVerified18 (w : Bool → ℕ → ℕ → ℕ) (x c : ℝ) (cp : 0 < c)
    (cert : ∀ i j, between (w false i j) (w true i j) (c * Arrival.kernel x i j))
    (d : ℕ) (ok : aaVerify18 w d = true) :
    (d:ℝ) < 1000*nScore x 18 ∧ 1000*nScore x 18 < (d:ℝ)+1 := by
  apply aaTest18 w x c cp cert d
  simp only [aaTestN,aaTestD,abCount]
  simp only [aaVerify18,Bool.and_eq_true,Nat.blt_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

#print axioms aaVerified18
end Pairing.Work.Growth
