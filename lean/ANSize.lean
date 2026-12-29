import ANCollect
noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2100000
variable {n d e r g : ℕ} {a : ℝ}

def anCommon (n d : ℕ) := Nat.gcd d n
def anEnd (n : ℕ) (f : ℕ → ℕ) (j : ℕ × ℕ) := (anClass n f j).sup id
def anCap (n : ℕ) (j : ℕ × ℕ) := (n-1)/j.1
def anKeys (n : ℕ) (f : ℕ → ℕ) := (Icc 2 (n-1)).image (anKey n f)

/-- Use the largest occupied index per class. -/
theorem anGrouped (hn : 4 ≤ n) (ap : 0 < a) :
    ((n:ℝ)^a)^4 * ahLoss n a ≤ anBudget n a (anCommon n) (anEnd n (anCommon n)) := by
  apply anCollect hn ap (fun _ _ => dvd_refl _)
  intro i hi
  exact le_sup (s:=anClass n (anCommon n) (anKey n (anCommon n) i)) (f:=id)
    (mem_filter.mpr ⟨hi,rfl⟩)

theorem anCapped {f : ℕ → ℕ} (hn : 4 ≤ n) (ap : 0 < a)
    (dv : ∀ d ∈ Icc 2 (n-1), f d ∣ Nat.gcd d n) :
    ((n:ℝ)^a)^4 * ahLoss n a ≤ anBudget n a f (anCap n) := by
  apply anCollect hn ap dv
  intro i hi
  obtain ⟨l,u⟩ := mem_Icc.mp hi
  apply (Nat.le_div_iff_mul_le (Nat.div_pos u (by omega))).mpr
  rw [mul_comm]
  exact Nat.div_mul_le_self _ _

/-- Ignore gcd data altogether, charging only by the count of multiples. -/
theorem anBySize (hn : 4 ≤ n) (ap : 0 < a) :
    ((n:ℝ)^a)^4 * ahLoss n a ≤ anBudget n a (fun _ => 1) (anCap n) :=
  anCapped hn ap (fun _ _ => one_dvd _)

/-- Split at k times the first integer above the square root. -/
theorem anSplit {f : ℕ → ℕ} {S : Finset ℕ} (cover : ∀ d, f d ∈ S)
    {k : ℕ} (kp : 0 < k) :
    (anKeys n f).card ≤ (k*((n-1).sqrt+1)-2) + ((n-1).sqrt/k)*S.card := by
  let m := n-1
  let s := m.sqrt
  let L := Icc 2 (k*(s+1)-1)
  let H := (Icc 1 (s/k)) ×ˢ S
  have sub : anKeys n f ⊆ (L.image (anKey n f)) ∪ H := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    rcases lt_or_ge i (k*(s+1)) with sm|big
    · exact mem_union_left _ (mem_image_of_mem _ (mem_Icc.mpr ⟨l,by omega⟩))
    have r : m/i ≤ s/k := by
      apply (Nat.le_div_iff_mul_le kp).mpr
      by_contra! high
      have sq : (s+1)*(s+1) ≤ m := calc
        _ ≤ (m/i*k)*(s+1) := Nat.mul_le_mul_right _ high
        _ = m/i*(k*(s+1)) := Nat.mul_assoc ..
        _ ≤ m/i*i := Nat.mul_le_mul_left _ big
        _ ≤ m := Nat.div_mul_le_self _ _
      exact (Nat.lt_succ_sqrt m).not_ge sq
    exact mem_union_right _ (mem_product.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos u (by omega),r⟩,cover i⟩)
  have b := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right card_image_le H.card)
  simp only [L,H,card_product,Nat.card_Icc,Nat.add_sub_cancel] at b
  change _ ≤ k*(s+1)-2+s/k*S.card
  have x : 0 < k*(s+1) := by positivity
  omega

theorem anSix (hn : 4 ≤ n) (card : n.divisors.card ≤ 8) :
    (anKeys n (anCommon n)).card ≤ 6*(n-1).sqrt := by
  have b := anSplit (n:=n) (f:=anCommon n) (S:=n.divisors)
    (fun i => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right i n,by omega⟩) (show 0<2 by decide)
  have h := Nat.mul_le_mul_left ((n-1).sqrt/2) card
  omega

theorem anTwo (n : ℕ) :
    (anKeys n (fun _ => 1)).card ≤ 2*(n-1).sqrt := by
  have b := anSplit (n:=n) (f:=fun _ => 1) (S:={1}) (by simp) (show 0<1 by decide)
  simp only [card_singleton,Nat.div_one,mul_one,one_mul] at b
  omega

#print axioms anGrouped
#print axioms anBySize
#print axioms anSix
#print axioms anTwo
end Pairing.Work.Growth
