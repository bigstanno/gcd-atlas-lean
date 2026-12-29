import SeriesControl
open Filter
open scoped Topology
noncomputable section
namespace Pairing.Coef
set_option maxHeartbeats 2800000
def one (_ : ℕ) : ℝ := 1
def g (i : ℕ) : ℝ := (Nat.gcd 2 (i+1):ℝ)^2
def colB (i : ℕ) := g i / j i
def peakB (i : ℕ) := g i / (j i)^2
def off (n : ℕ × ℕ) : ℝ := if n.1=n.2 then 0 else 1
def reduced (n : ℕ × ℕ) : ℝ :=
  if n.2<n.1 ∧ (n.1+1).Coprime (n.2+1) then 2/j n.1 else 0
def invPair (n : ℕ × ℕ) := 1/pair n
def link (n : ℕ × ℕ) := (Nat.gcd (n.1+1) (n.2+1):ℝ)^2 / pair n
def triB (n : ℕ × ℕ) := colB n.1 * colB n.2 * link n
def S := val colB one
def E := val invPair reduced
def X (a : ℝ) := val triB off a + 2*val peakB one a
def K (a : ℝ) := X a/(E a*S a)
def D (a : ℝ) := ((2:ℝ)^a + (2:ℝ)^(-a))/((a-1)*S a)
lemma j1 (i : ℕ) : 1≤j i := by unfold j; simp
lemma pair1 (n : ℕ × ℕ) : 1≤pair n := one_le_mul_of_one_le_of_one_le (j1 _) (j1 _)
lemma gp (i : ℕ) : 0<g i := by
  have h := Nat.gcd_pos_of_pos_left (i+1) (by decide : 0<2)
  unfold g;positivity
lemma gu (i : ℕ) : g i≤4 := by
  have h : (Nat.gcd 2 (i+1):ℝ)≤2 := by exact_mod_cast Nat.gcd_le_left (i+1) (by decide : 0<2)
  unfold g;nlinarith [Nat.cast_nonneg (α:=ℝ) (Nat.gcd 2 (i+1))]
lemma colN : Nice j colB one := by
  refine ⟨sm,j1,fun _ => by norm_num [one],fun _ => by norm_num [one],
    fun i => div_pos (gp i) (jp i),fun i => div_le_div_of_nonneg_right (by linarith [gu i]) (jp i).le⟩
lemma peakN : Nice j peakB one := by
  refine ⟨sm,j1,fun _ => by norm_num [one],fun _ => by norm_num [one],
    fun i => div_pos (gp i) (pow_pos (jp i) _),fun i => ?_⟩
  exact div_le_div₀ (by norm_num) (by linarith [gu i]) (jp i) (by nlinarith [j1 i])
lemma edgeN : Nice pair invPair reduced := by
  refine ⟨sm2,pair1,?_,?_,?_,?_⟩
  · intro n;have := jp n.1;unfold reduced;split <;> positivity
  · intro n;unfold reduced;split
    · rw [div_le_iff₀ (jp _)];linarith [j1 n.1]
    norm_num
  · intro n;exact div_pos one_pos (by linarith [pair1 n])
  exact fun n => div_le_div_of_nonneg_right (by norm_num) (by linarith [pair1 n])
lemma triN : Nice pair triB off := by
  have pos (n : ℕ × ℕ) : 0<pair n := by linarith [pair1 n]
  refine ⟨sm2,pair1,fun n => by unfold off;split <;> norm_num,fun n => by unfold off;split <;> norm_num,?_,?_⟩
  · intro n
    have := Nat.gcd_pos_of_pos_left (n.2+1) (Nat.succ_pos n.1)
    exact mul_pos (mul_pos (colN.bp _) (colN.bp _)) (div_pos (by positivity) (pos _))
  intro n
  have l : link n ≤ 1 := by
    rw [link,div_le_one (pos _),pow_two]
    apply mul_le_mul _ _ (by positivity) (jp _).le
    · unfold j;exact_mod_cast Nat.gcd_le_left (n.2+1) (Nat.succ_pos n.1)
    unfold j;exact_mod_cast Nat.gcd_le_right (n.1+1) (Nat.succ_pos n.2)
  apply (mul_le_of_le_one_right (mul_pos (colN.bp _) (colN.bp _)).le l).trans
  rw [colB,colB,div_mul_div_comm]
  exact div_le_div_of_nonneg_right ((mul_le_mul (gu _) (gu _) (gp _).le (by norm_num)).trans (by norm_num)) (pos _).le
#print axioms triN
end Pairing.Coef
