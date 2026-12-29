import ZMassH

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

/-- Adding 1/n to the numerator can no longer increase its average
once H(n-1) reaches one. Equality occurs from d=2 to d=3. -/
theorem zHAnti {m n : ℕ} (hm : 2 ≤ m) (le : m ≤ n) : zH n ≤ zH m := by
  induction n,le using Nat.le_induction with
  | base => exact le_rfl
  | succ n mn ih =>
    refine le_trans ?_ ih
    have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    let f (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
    have one : 1 ≤ ∑ i ∈ range (n-1), f i := by
      rw [show (1:ℝ) = f 0 by norm_num [f]]
      exact single_le_sum (f:=f) (fun _ _ => by unfold f; positivity)
        (mem_range.mpr (by omega))
    have step := sum_range_succ f (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),
      show f (n-1) = 1 / (n:ℝ) by
        unfold f
        rw [← Nat.cast_add_one,Nat.sub_add_cancel (by omega : 1 ≤ n)]] at step
    change (∑ i ∈ range (n+1-1), f i) / ((n+1:ℕ):ℝ) ≤ (∑ i ∈ range (n-1), f i) / n
    rw [Nat.add_sub_cancel,step,Nat.cast_add_one,div_le_div_iff₀ (by positivity) pn,
      add_mul,one_div,inv_mul_cancel₀ pn.ne']
    linarith only [one]

/-- Integer upper sum, rounding each reciprocal up in units of 1/60000000.
Divisibility by 60 preserves equality at d=2, 3, and 7. -/
private def zhUpper : ℕ → ℕ
  | 0 => 0
  | i+1 => zhUpper i + (60000000+i)/(i+1)

private theorem zhReal (n : ℕ) :
    60000000 * (∑ i ∈ range n, (1:ℝ)/((i:ℝ)+1)) ≤ (zhUpper n:ℝ) := by
  induction n with
  | zero => simp [zhUpper]
  | succ n ih =>
    rw [zhUpper,sum_range_succ,mul_add,Nat.cast_add]
    refine add_le_add ih ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
    have eq := Nat.mod_add_div (60000000+n) (n+1)
    have lt := Nat.mod_lt (60000000+n) (by omega : 0 < n+1)
    exact_mod_cast (show 60000000 ≤ (n+1)*((60000000+n)/(n+1)) by omega)

private theorem zhBound {d c : ℕ} (pos : 0 < d) (cert : zhUpper (d-1) ≤ 60000*d*c) :
    zH d ≤ (c:ℝ)/1000 := by
  have h := (zhReal (d-1)).trans (Nat.cast_le (α:=ℝ) |>.mpr cert)
  push_cast at h
  rw [zH,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]

theorem zH2 : zH 2 ≤ (500:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=2) (c:=500) (by decide) (by decide +kernel)

theorem zH3 : zH 3 ≤ (500:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=3) (c:=500) (by decide) (by decide +kernel)

theorem zH5 : zH 5 ≤ (417:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=5) (c:=417) (by decide) (by decide +kernel)

theorem zH6 : zH 6 ≤ (381:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=6) (c:=381) (by decide) (by decide +kernel)

theorem zH7 : zH 7 ≤ (350:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=7) (c:=350) (by decide) (by decide +kernel)

theorem zH10 : zH 10 ≤ (283:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=10) (c:=283) (by decide) (by decide +kernel)

theorem zH11 : zH 11 ≤ (267:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=11) (c:=267) (by decide) (by decide +kernel)

theorem zH13 : zH 13 ≤ (239:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=13) (c:=239) (by decide) (by decide +kernel)

theorem zH14 : zH 14 ≤ (228:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=14) (c:=228) (by decide) (by decide +kernel)

theorem zH22 : zH 22 ≤ (166:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=22) (c:=166) (by decide) (by decide +kernel)

theorem zH26 : zH 26 ≤ (147:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=26) (c:=147) (by decide) (by decide +kernel)

theorem zH33 : zH 33 ≤ (123:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=33) (c:=123) (by decide) (by decide +kernel)

theorem zH55 : zH 55 ≤ (84:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=55) (c:=84) (by decide) (by decide +kernel)

theorem zH66 : zH 66 ≤ (73:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=66) (c:=73) (by decide) (by decide +kernel)

theorem zH77 : zH 77 ≤ (64:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=77) (c:=64) (by decide) (by decide +kernel)

theorem zH110 : zH 110 ≤ (48:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=110) (c:=48) (by decide) (by decide +kernel)

theorem zH121 : zH 121 ≤ (45:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=121) (c:=45) (by decide) (by decide +kernel)

theorem zH143 : zH 143 ≤ (39:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=143) (c:=39) (by decide) (by decide +kernel)

theorem zH154 : zH 154 ≤ (37:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=154) (c:=37) (by decide) (by decide +kernel)

theorem zH169 : zH 169 ≤ (34:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=169) (c:=34) (by decide) (by decide +kernel)

theorem zH242 : zH 242 ≤ (26:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=242) (c:=26) (by decide) (by decide +kernel)

theorem zH286 : zH 286 ≤ (22:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=286) (c:=22) (by decide) (by decide +kernel)

theorem zH338 : zH 338 ≤ (19:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using zhBound (d:=338) (c:=19) (by decide) (by decide +kernel)

#print axioms zHAnti
#print axioms zH2
#print axioms zH3
#print axioms zH5
#print axioms zH6
#print axioms zH7
#print axioms zH10
#print axioms zH11
#print axioms zH13
#print axioms zH14
#print axioms zH22
#print axioms zH26
#print axioms zH33
#print axioms zH55
#print axioms zH66
#print axioms zH77
#print axioms zH110
#print axioms zH121
#print axioms zH143
#print axioms zH154
#print axioms zH169
#print axioms zH242
#print axioms zH286
#print axioms zH338
end Pairing.Work.Growth
