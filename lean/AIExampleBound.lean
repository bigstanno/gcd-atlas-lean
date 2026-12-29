import AHMain

noncomputable section
namespace Pairing.Work.Growth
open Finset
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- The incoming row from AHCert.py. Here we certify the opposite bound. -/
private def aiIncoming : ℕ := 2279652792443850299142085443580232620288383581911244990434619471173308970154609657888283321111712628492931426828293178330244801552003901910754091342269647597189398156158974834122102718996121570071308601232288241498751801655377146282862231691375228223905207592859543357848764755363240313791698719043906233892698903654097062829161689252065257866581099570162710112278032042125089972744949009652633451381104379456111088928285607225414871890732248239423810068435545351953991826219401940889762563652380872624512540856598467043458331494553623671370439457120649516408156501634614595330493782622331656141559258893453555176382727357151890248141345451236635223922297343960409092274722977269396630684948343074161564072341920372497576611258016081556035310544480235461817051889315219457651185932030391195265281063814498174962260248161119239475906813341718140543166800068177875593258887254247767147421301021742389095382405240919957076733851290943818710550316170085915056295100141712269651871442461840281980140465340581680596365007204369982025896535418805727813678967175766698849647861063392128888521723616981004848912796407805296249705868414781800470192771249404853366806481314790093307840671834788838098977649773733483537530063

theorem aiMeanUpper : ahMu ≤ (26:ℝ)/100000 := by
  have t := ahHi aiIncoming (fun i => aaDen i 101) 2626000000000
    (by decide +kernel) (by decide +kernel)
  rw [ahMuEq]
  unfold ahRaw ahValue at t
  unfold ahCross
  norm_num only [Nat.cast_ofNat] at t
  linarith only [t]

private theorem aiKernelLower (i j : Fin 101) : 1 ≤ 65536 * Arrival.kernel 1 i j := by
  have p := mul_pos (Arrival.sizePos i.val) (Arrival.sizePos j.val)
  have u (k : Fin 101) : Arrival.size k ≤ 101 := by
    rw [← Arrival.castSize]
    exact_mod_cast k.isLt
  have g : (1:ℝ) ≤ Nat.gcd (i.val+1) (j.val+1) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (Nat.succ_pos i.val)
  have z := mul_le_mul (u i) (u j) (Arrival.sizePos j.val).le (by norm_num)
  rw [Study03.kernelValue,← mul_div_assoc,le_div_iff₀ p]
  linarith only [z,one_le_pow₀ g (n:=2)]

private theorem aiPoint (k : Fin 101 × Fin 101) :
    aeW (15/16) k ≤ 2*aeW 1 k := by
  let t := Arrival.kernel 1 k.1 k.2
  have p : 0 < t := Study03.kn _ _
  rw [aeW,Halves.power,aeW]
  change t^(15/16:ℝ) ≤ 2*t
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (16:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast p.le,
    show (15/16:ℝ) * (↑(16:ℕ):ℝ) = (↑(15:ℕ):ℝ) by norm_num,
    Real.rpow_natCast, mul_pow]
  have u : 1 ≤ 65536*t := aiKernelLower k.1 k.2
  linarith only [mul_le_mul_of_nonneg_right u (pow_pos p 15).le]

theorem aiEdgeUpper : (∑ k ∈ acPairs 101, aeW (15/16) k) ≤ 404 := by
  refine (sum_le_sum (fun k _ => aiPoint k)).trans ?_
  rw [← mul_sum]
  have h := Study03.mean_upper 101
  rw [Study03.edges_eq,← Study03.bridge,div_le_iff₀ (by positivity)] at h
  rw [← aeSum] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold aeW
  linarith only [h]

#print axioms aiMeanUpper
#print axioms aiEdgeUpper
end Pairing.Work.Growth
