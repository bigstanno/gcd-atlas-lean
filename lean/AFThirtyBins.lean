import AFThirtyTable
noncomputable section
namespace Pairing.Work.Growth
open Finset Equiv
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

def afK (d : ℕ) := (d^8).log2
def afB (r : Bool) (a d : ℕ) := if r then a - afK d else afK d
def afTop (r : Bool) (i : ℕ) := if r then 256-i+2 else i+1
def afBot (r : Bool) (i : ℕ) := if r then 256-i-1 else i-1
def afU (r : Bool) (a : AFPair) := afB r 256 (afO a)
def afV (r : Bool) (a : AFPair × AFPair) := afB r 88 (afE a.1) + afB r 168 (afL a.2)
theorem afBounds : ∀ a ∈ afP, afK (afE a) ≤ 88 ∧ afK (afL a) ≤ 168 ∧ afK (afO a) ≤ 256 := by
  have h : afP.all (fun a => decide (afK (afE a) ≤ 88 ∧ afK (afL a) ≤ 168 ∧ afK (afO a) ≤ 256)) = true := by decide +kernel
  simpa using h
attribute [local irreducible] afP afPairs afE afL afO
private theorem afLo {i j : ℕ} {x : ℝ} (h : i * aaStep - j * aaStep ≤ x) :
    ((i-j:ℕ):ℝ)*aaStep ≤ max x 0 := by
  rcases le_total j i with le|le
  · rw [Nat.cast_sub le,sub_mul]
    exact h.trans (le_max_left _ _)
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,zero_mul]
    exact le_max_right _ _
private theorem afHi {i j : ℕ} {x : ℝ} (h : x ≤ i * aaStep - j * aaStep) :
    max x 0 ≤ ((i-j:ℕ):ℝ)*aaStep := by
  apply max_le _ (mul_nonneg (Nat.cast_nonneg _) aaStepPos.le)
  rcases le_total j i with le|le
  · rw [Nat.cast_sub le,sub_mul]
    exact h
  · exact h.trans ((sub_nonpos.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr le) aaStepPos.le)).trans
      (mul_nonneg (Nat.cast_nonneg _) aaStepPos.le))
theorem afOLo (r : Bool) {i : ℕ} {x : ℝ} (lo : i * aaStep ≤ x)
    (up : x ≤ ((i:ℝ)+1)*aaStep) (a : AFPair) (ha : a ∈ afP) :
    (↑(afBot r i - afU r a : ℕ):ℝ)*aaStep ≤ afH r x (afO a) := by
  have hp : 0 < afO a := by rw [afO]; exact Nat.mul_pos (afEP a) (afLP a)
  obtain ⟨l,h⟩ := aaLogBox hp
  change (afK (afO a):ℝ)*aaStep ≤ _ at l
  change _ ≤ ((afK (afO a):ℝ)+1)*aaStep at h
  have b := (afBounds a ha).2.2
  cases r
  · change (↑(i-1-afK (afO a) : ℕ):ℝ)*aaStep ≤ max (x - Real.log (afO a)) 0
    rw [Nat.sub_sub,add_comm 1]
    apply afLo
    push_cast
    linarith only [lo,h]
  · change (↑(256-i-1-(256-afK (afO a)) : ℕ):ℝ)*aaStep ≤ max (Real.log (afO a)-x) 0
    rw [show 256-i-1-(256-afK (afO a)) = afK (afO a) - (i+1) by omega]
    apply afLo
    push_cast
    linarith only [up,l]

theorem afNHi (r : Bool) {i : ℕ} {x : ℝ} (lo : i * aaStep ≤ x)
    (up : x ≤ ((i:ℝ)+1)*aaStep) (hi : i ≤ 256) (a : AFPair × AFPair) (ha : a ∈ afPairs) :
    afH r x (afN a) ≤ (↑(afTop r i - afV r a : ℕ):ℝ)*aaStep := by
  unfold afPairs at ha
  obtain ⟨e,he,he'⟩ := List.mem_flatMap.mp ha
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he'
  have e0 := afEP e
  have l0 := afLP f
  have edge := aaLogBox e0
  have leg := aaLogBox l0
  have eb := (afBounds e he).1
  have lb := (afBounds f hf).2.1
  unfold afH afN afV afB afTop
  simp only [Nat.cast_mul,Real.log_mul (Nat.cast_pos.mpr e0).ne' (Nat.cast_pos.mpr l0).ne']
  cases r <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> apply afHi
  · unfold afK; push_cast; linarith only [up,edge.1,leg.1]
  · rw [Nat.cast_add,Nat.cast_sub hi,Nat.cast_add,Nat.cast_sub eb,Nat.cast_sub lb]
    unfold afK; push_cast; linarith only [lo,edge.2,leg.2]

#print axioms afOLo
#print axioms afNHi
end Pairing.Work.Growth
