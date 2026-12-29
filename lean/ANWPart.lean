import ANWitnessTable
import ANSlice
noncomputable section
namespace Pairing.Work.Growth
set_option maxRecDepth 16000
set_option shiftLeft.threshold 120000
set_option maxHeartbeats 9000000

private theorem anEmpty (g : ℕ → ℕ) : alIntSum 0 g = 0 := rfl

theorem anIntAppend {g : ℕ → ℕ} {s r x y : ℕ}
    (l : alIntSum s g = x) (u : alIntSum r (fun i => g (s+i)) = y) :
    alIntSum (s+r) g = x+y := by rw [anAdd,l,u]
private def anTermX1 := alMasked 9 anWX 0
private theorem anSumX1p0 : alIntSum 123 (fun i => anTermX1 (0+i)) = 52045595826253 := by decide +kernel
private theorem anSumX1p123 : alIntSum 123 (fun i => anTermX1 (123+i)) = 33553350537521 := by decide +kernel
private theorem anSumX1p246 : alIntSum 123 (fun i => anTermX1 (246+i)) = 27415311191565 := by decide +kernel
private theorem anSumX1p369 : alIntSum 123 (fun i => anTermX1 (369+i)) = 22447016555498 := by decide +kernel
private theorem anSumX1p492 : alIntSum 123 (fun i => anTermX1 (492+i)) = 22018061504324 := by decide +kernel
private theorem anSumX1p615 : alIntSum 123 (fun i => anTermX1 (615+i)) = 20380462558009 := by decide +kernel
private theorem anSumX1p738 : alIntSum 123 (fun i => anTermX1 (738+i)) = 17787557372292 := by decide +kernel
private theorem anSumX1p861 : alIntSum 123 (fun i => anTermX1 (861+i)) = 18166697969219 := by decide +kernel
private theorem anSumX1p984 : alIntSum 123 (fun i => anTermX1 (984+i)) = 17313544490002 := by decide +kernel
private theorem anSumX1p1107 : alIntSum 123 (fun i => anTermX1 (1107+i)) = 15427777812218 := by decide +kernel
private theorem anSumX1p1230 : alIntSum 123 (fun i => anTermX1 (1230+i)) = 16010059602730 := by decide +kernel
private theorem anSumX1p1353 : alIntSum 123 (fun i => anTermX1 (1353+i)) = 15460273392799 := by decide +kernel
private theorem anSumX1p1476 : alIntSum 123 (fun i => anTermX1 (1476+i)) = 13919363958953 := by decide +kernel
private theorem anSumX1p1599 : alIntSum 123 (fun i => anTermX1 (1599+i)) = 14568969003450 := by decide +kernel
private theorem anSumX1p1722 : alIntSum 123 (fun i => anTermX1 (1722+i)) = 14174573035114 := by decide +kernel
attribute [local irreducible] alIntSum in
private theorem anTotalX1 : alIntSum 1845 (alMasked 9 anWX 0) = 320688614809947 :=
  (anIntAppend (g:=anTermX1) (s:=1722) (r:=123) (anIntAppend (g:=anTermX1) (s:=1599) (r:=123) (anIntAppend (g:=anTermX1) (s:=1476) (r:=123) (anIntAppend (g:=anTermX1) (s:=1353) (r:=123) (anIntAppend (g:=anTermX1) (s:=1230) (r:=123) (anIntAppend (g:=anTermX1) (s:=1107) (r:=123) (anIntAppend (g:=anTermX1) (s:=984) (r:=123) (anIntAppend (g:=anTermX1) (s:=861) (r:=123) (anIntAppend (g:=anTermX1) (s:=738) (r:=123) (anIntAppend (g:=anTermX1) (s:=615) (r:=123) (anIntAppend (g:=anTermX1) (s:=492) (r:=123) (anIntAppend (g:=anTermX1) (s:=369) (r:=123) (anIntAppend (g:=anTermX1) (s:=246) (r:=123) (anIntAppend (g:=anTermX1) (s:=123) (r:=123) (anIntAppend (g:=anTermX1) (s:=0) (r:=123) (anEmpty anTermX1) anSumX1p0) anSumX1p123) anSumX1p246) anSumX1p369) anSumX1p492) anSumX1p615) anSumX1p738) anSumX1p861) anSumX1p984) anSumX1p1107) anSumX1p1230) anSumX1p1353) anSumX1p1476) anSumX1p1599) anSumX1p1722)
private def anTermX2 := fun i => (alMasked 9 anWX 0 i)^2
private theorem anSumX2p0 : alIntSum 123 (fun i => anTermX2 (0+i)) = 229064826457154431958443835 := by decide +kernel
private theorem anSumX2p123 : alIntSum 123 (fun i => anTermX2 (123+i)) = 80886715432556457589905293 := by decide +kernel
private theorem anSumX2p246 : alIntSum 123 (fun i => anTermX2 (246+i)) = 53791346347172270364215439 := by decide +kernel
private theorem anSumX2p369 : alIntSum 123 (fun i => anTermX2 (369+i)) = 38792605615719964922067560 := by decide +kernel
private theorem anSumX2p492 : alIntSum 123 (fun i => anTermX2 (492+i)) = 34649301762951603303479356 := by decide +kernel
private theorem anSumX2p615 : alIntSum 123 (fun i => anTermX2 (615+i)) = 29680759192709865448060261 := by decide +kernel
private theorem anSumX2p738 : alIntSum 123 (fun i => anTermX2 (738+i)) = 24344314482680334065513270 := by decide +kernel
private theorem anSumX2p861 : alIntSum 123 (fun i => anTermX2 (861+i)) = 23578635618863228664192253 := by decide +kernel
private theorem anSumX2p984 : alIntSum 123 (fun i => anTermX2 (984+i)) = 21414957309294560246749514 := by decide +kernel
private theorem anSumX2p1107 : alIntSum 123 (fun i => anTermX2 (1107+i)) = 18311084394189022097869962 := by decide +kernel
private theorem anSumX2p1230 : alIntSum 123 (fun i => anTermX2 (1230+i)) = 18310749535254437797278250 := by decide +kernel
private theorem anSumX2p1353 : alIntSum 123 (fun i => anTermX2 (1353+i)) = 17074435570574932267501093 := by decide +kernel
private theorem anSumX2p1476 : alIntSum 123 (fun i => anTermX2 (1476+i)) = 14904749927976789909178211 := by decide +kernel
private theorem anSumX2p1599 : alIntSum 123 (fun i => anTermX2 (1599+i)) = 15162079927139425379981460 := by decide +kernel
private theorem anSumX2p1722 : alIntSum 123 (fun i => anTermX2 (1722+i)) = 14352155841703622406087158 := by decide +kernel
attribute [local irreducible] alIntSum in
private theorem anTotalX2 : alIntSum 1845 (fun i => (alMasked 9 anWX 0 i)^2) = 634318717415940946420522915 :=
  (anIntAppend (g:=anTermX2) (s:=1722) (r:=123) (anIntAppend (g:=anTermX2) (s:=1599) (r:=123) (anIntAppend (g:=anTermX2) (s:=1476) (r:=123) (anIntAppend (g:=anTermX2) (s:=1353) (r:=123) (anIntAppend (g:=anTermX2) (s:=1230) (r:=123) (anIntAppend (g:=anTermX2) (s:=1107) (r:=123) (anIntAppend (g:=anTermX2) (s:=984) (r:=123) (anIntAppend (g:=anTermX2) (s:=861) (r:=123) (anIntAppend (g:=anTermX2) (s:=738) (r:=123) (anIntAppend (g:=anTermX2) (s:=615) (r:=123) (anIntAppend (g:=anTermX2) (s:=492) (r:=123) (anIntAppend (g:=anTermX2) (s:=369) (r:=123) (anIntAppend (g:=anTermX2) (s:=246) (r:=123) (anIntAppend (g:=anTermX2) (s:=123) (r:=123) (anIntAppend (g:=anTermX2) (s:=0) (r:=123) (anEmpty anTermX2) anSumX2p0) anSumX2p123) anSumX2p246) anSumX2p369) anSumX2p492) anSumX2p615) anSumX2p738) anSumX2p861) anSumX2p984) anSumX2p1107) anSumX2p1230) anSumX2p1353) anSumX2p1476) anSumX2p1599) anSumX2p1722)
private def anTermY1 := alMasked 1 anWY 0
private theorem anSumY1p0 : alIntSum 123 (fun i => anTermY1 (0+i)) = 1046881414742920 := by decide +kernel
private theorem anSumY1p123 : alIntSum 123 (fun i => anTermY1 (123+i)) = 726094253522324 := by decide +kernel
private theorem anSumY1p246 : alIntSum 123 (fun i => anTermY1 (246+i)) = 600566138972947 := by decide +kernel
private theorem anSumY1p369 : alIntSum 123 (fun i => anTermY1 (369+i)) = 472734353530378 := by decide +kernel
private theorem anSumY1p492 : alIntSum 123 (fun i => anTermY1 (492+i)) = 482027921099748 := by decide +kernel
private theorem anSumY1p615 : alIntSum 123 (fun i => anTermY1 (615+i)) = 438104163594551 := by decide +kernel
private theorem anSumY1p738 : alIntSum 123 (fun i => anTermY1 (738+i)) = 417700766765403 := by decide +kernel
private theorem anSumY1p861 : alIntSum 123 (fun i => anTermY1 (861+i)) = 511638708871986 := by decide +kernel
private theorem anSumY1p984 : alIntSum 123 (fun i => anTermY1 (984+i)) = 379396730967349 := by decide +kernel
private theorem anSumY1p1107 : alIntSum 123 (fun i => anTermY1 (1107+i)) = 357143347157353 := by decide +kernel
private theorem anSumY1p1230 : alIntSum 123 (fun i => anTermY1 (1230+i)) = 349420430153822 := by decide +kernel
private theorem anSumY1p1353 : alIntSum 123 (fun i => anTermY1 (1353+i)) = 301881978181685 := by decide +kernel
private theorem anSumY1p1476 : alIntSum 123 (fun i => anTermY1 (1476+i)) = 327636861524850 := by decide +kernel
private theorem anSumY1p1599 : alIntSum 123 (fun i => anTermY1 (1599+i)) = 312621182386667 := by decide +kernel
private theorem anSumY1p1722 : alIntSum 123 (fun i => anTermY1 (1722+i)) = 260030028270688 := by decide +kernel
attribute [local irreducible] alIntSum in
private theorem anTotalY1 : alIntSum 1845 (alMasked 1 anWY 0) = 6983878279742671 :=
  (anIntAppend (g:=anTermY1) (s:=1722) (r:=123) (anIntAppend (g:=anTermY1) (s:=1599) (r:=123) (anIntAppend (g:=anTermY1) (s:=1476) (r:=123) (anIntAppend (g:=anTermY1) (s:=1353) (r:=123) (anIntAppend (g:=anTermY1) (s:=1230) (r:=123) (anIntAppend (g:=anTermY1) (s:=1107) (r:=123) (anIntAppend (g:=anTermY1) (s:=984) (r:=123) (anIntAppend (g:=anTermY1) (s:=861) (r:=123) (anIntAppend (g:=anTermY1) (s:=738) (r:=123) (anIntAppend (g:=anTermY1) (s:=615) (r:=123) (anIntAppend (g:=anTermY1) (s:=492) (r:=123) (anIntAppend (g:=anTermY1) (s:=369) (r:=123) (anIntAppend (g:=anTermY1) (s:=246) (r:=123) (anIntAppend (g:=anTermY1) (s:=123) (r:=123) (anIntAppend (g:=anTermY1) (s:=0) (r:=123) (anEmpty anTermY1) anSumY1p0) anSumY1p123) anSumY1p246) anSumY1p369) anSumY1p492) anSumY1p615) anSumY1p738) anSumY1p861) anSumY1p984) anSumY1p1107) anSumY1p1230) anSumY1p1353) anSumY1p1476) anSumY1p1599) anSumY1p1722)
private def anTermY2 := fun i => (alMasked 1 anWY 0 i)^2
private theorem anSumY2p0 : alIntSum 123 (fun i => anTermY2 (0+i)) = 23694510770819216362330791696 := by decide +kernel
private theorem anSumY2p123 : alIntSum 123 (fun i => anTermY2 (123+i)) = 20796816952755537639741549456 := by decide +kernel
private theorem anSumY2p246 : alIntSum 123 (fun i => anTermY2 (246+i)) = 13231280437879784043409033519 := by decide +kernel
private theorem anSumY2p369 : alIntSum 123 (fun i => anTermY2 (369+i)) = 8024417937485265763050476606 := by decide +kernel
private theorem anSumY2p492 : alIntSum 123 (fun i => anTermY2 (492+i)) = 8452777745374318183305034774 := by decide +kernel
private theorem anSumY2p615 : alIntSum 123 (fun i => anTermY2 (615+i)) = 7055836949505114785945354879 := by decide +kernel
private theorem anSumY2p738 : alIntSum 123 (fun i => anTermY2 (738+i)) = 6237319876724266442956493607 := by decide +kernel
private theorem anSumY2p861 : alIntSum 123 (fun i => anTermY2 (861+i)) = 48738742412190965113880069842 := by decide +kernel
private theorem anSumY2p984 : alIntSum 123 (fun i => anTermY2 (984+i)) = 5297225415305341005757593303 := by decide +kernel
private theorem anSumY2p1107 : alIntSum 123 (fun i => anTermY2 (1107+i)) = 4758181656125061220143552365 := by decide +kernel
private theorem anSumY2p1230 : alIntSum 123 (fun i => anTermY2 (1230+i)) = 4433186558276590102166379746 := by decide +kernel
private theorem anSumY2p1353 : alIntSum 123 (fun i => anTermY2 (1353+i)) = 3258142037258876216374445073 := by decide +kernel
private theorem anSumY2p1476 : alIntSum 123 (fun i => anTermY2 (1476+i)) = 3892439046069045257134883470 := by decide +kernel
private theorem anSumY2p1599 : alIntSum 123 (fun i => anTermY2 (1599+i)) = 3604373832345541035445564719 := by decide +kernel
private theorem anSumY2p1722 : alIntSum 123 (fun i => anTermY2 (1722+i)) = 1624665494715516958472924602 := by decide +kernel
attribute [local irreducible] alIntSum in
private theorem anTotalY2 : alIntSum 1845 (fun i => (alMasked 1 anWY 0 i)^2) = 163099917122830440130114147657 :=
  (anIntAppend (g:=anTermY2) (s:=1722) (r:=123) (anIntAppend (g:=anTermY2) (s:=1599) (r:=123) (anIntAppend (g:=anTermY2) (s:=1476) (r:=123) (anIntAppend (g:=anTermY2) (s:=1353) (r:=123) (anIntAppend (g:=anTermY2) (s:=1230) (r:=123) (anIntAppend (g:=anTermY2) (s:=1107) (r:=123) (anIntAppend (g:=anTermY2) (s:=984) (r:=123) (anIntAppend (g:=anTermY2) (s:=861) (r:=123) (anIntAppend (g:=anTermY2) (s:=738) (r:=123) (anIntAppend (g:=anTermY2) (s:=615) (r:=123) (anIntAppend (g:=anTermY2) (s:=492) (r:=123) (anIntAppend (g:=anTermY2) (s:=369) (r:=123) (anIntAppend (g:=anTermY2) (s:=246) (r:=123) (anIntAppend (g:=anTermY2) (s:=123) (r:=123) (anIntAppend (g:=anTermY2) (s:=0) (r:=123) (anEmpty anTermY2) anSumY2p0) anSumY2p123) anSumY2p246) anSumY2p369) anSumY2p492) anSumY2p615) anSumY2p738) anSumY2p861) anSumY2p984) anSumY2p1107) anSumY2p1230) anSumY2p1353) anSumY2p1476) anSumY2p1599) anSumY2p1722)
private def anTermZ1 := alMasked 9 anWZ 1
private theorem anSumZ1p0 : alIntSum 123 (fun i => anTermZ1 (0+i)) = 340094046195291 := by decide +kernel
private theorem anSumZ1p123 : alIntSum 123 (fun i => anTermZ1 (123+i)) = 155284673095416 := by decide +kernel
private theorem anSumZ1p246 : alIntSum 123 (fun i => anTermZ1 (246+i)) = 92636547848720 := by decide +kernel
private theorem anSumZ1p369 : alIntSum 123 (fun i => anTermZ1 (369+i)) = 80562119466440 := by decide +kernel
private theorem anSumZ1p492 : alIntSum 123 (fun i => anTermZ1 (492+i)) = 60230274610115 := by decide +kernel
private theorem anSumZ1p615 : alIntSum 123 (fun i => anTermZ1 (615+i)) = 112035263131146 := by decide +kernel
private theorem anSumZ1p738 : alIntSum 123 (fun i => anTermZ1 (738+i)) = 42757929473534 := by decide +kernel
private theorem anSumZ1p861 : alIntSum 123 (fun i => anTermZ1 (861+i)) = 48009348124014 := by decide +kernel
private theorem anSumZ1p984 : alIntSum 123 (fun i => anTermZ1 (984+i)) = 37645868950972 := by decide +kernel
private theorem anSumZ1p1107 : alIntSum 123 (fun i => anTermZ1 (1107+i)) = 38875671133609 := by decide +kernel
private theorem anSumZ1p1230 : alIntSum 123 (fun i => anTermZ1 (1230+i)) = 84182212609573 := by decide +kernel
private theorem anSumZ1p1353 : alIntSum 123 (fun i => anTermZ1 (1353+i)) = 34953860899208 := by decide +kernel
private theorem anSumZ1p1476 : alIntSum 123 (fun i => anTermZ1 (1476+i)) = 26354839848401 := by decide +kernel
private theorem anSumZ1p1599 : alIntSum 123 (fun i => anTermZ1 (1599+i)) = 31095881415711 := by decide +kernel
private theorem anSumZ1p1722 : alIntSum 123 (fun i => anTermZ1 (1722+i)) = 25326243301787 := by decide +kernel
attribute [local irreducible] alIntSum in
private theorem anTotalZ1 : alIntSum 1845 (alMasked 9 anWZ 1) = 1210044780103937 :=
  (anIntAppend (g:=anTermZ1) (s:=1722) (r:=123) (anIntAppend (g:=anTermZ1) (s:=1599) (r:=123) (anIntAppend (g:=anTermZ1) (s:=1476) (r:=123) (anIntAppend (g:=anTermZ1) (s:=1353) (r:=123) (anIntAppend (g:=anTermZ1) (s:=1230) (r:=123) (anIntAppend (g:=anTermZ1) (s:=1107) (r:=123) (anIntAppend (g:=anTermZ1) (s:=984) (r:=123) (anIntAppend (g:=anTermZ1) (s:=861) (r:=123) (anIntAppend (g:=anTermZ1) (s:=738) (r:=123) (anIntAppend (g:=anTermZ1) (s:=615) (r:=123) (anIntAppend (g:=anTermZ1) (s:=492) (r:=123) (anIntAppend (g:=anTermZ1) (s:=369) (r:=123) (anIntAppend (g:=anTermZ1) (s:=246) (r:=123) (anIntAppend (g:=anTermZ1) (s:=123) (r:=123) (anIntAppend (g:=anTermZ1) (s:=0) (r:=123) (anEmpty anTermZ1) anSumZ1p0) anSumZ1p123) anSumZ1p246) anSumZ1p369) anSumZ1p492) anSumZ1p615) anSumZ1p738) anSumZ1p861) anSumZ1p984) anSumZ1p1107) anSumZ1p1230) anSumZ1p1353) anSumZ1p1476) anSumZ1p1599) anSumZ1p1722)
private def anTermZ2 := fun i => (alMasked 9 anWZ 1 i)^2
private theorem anSumZ2p0 : alIntSum 123 (fun i => anTermZ2 (0+i)) = 12422334936797686286792487027 := by decide +kernel
private theorem anSumZ2p123 : alIntSum 123 (fun i => anTermZ2 (123+i)) = 3808387826325452424900207840 := by decide +kernel
private theorem anSumZ2p246 : alIntSum 123 (fun i => anTermZ2 (246+i)) = 956311821931014491298561902 := by decide +kernel
private theorem anSumZ2p369 : alIntSum 123 (fun i => anTermZ2 (369+i)) = 1247132431607396124300864936 := by decide +kernel
private theorem anSumZ2p492 : alIntSum 123 (fun i => anTermZ2 (492+i)) = 420721804283438712945708081 := by decide +kernel
private theorem anSumZ2p615 : alIntSum 123 (fun i => anTermZ2 (615+i)) = 3605967977117574868052731248 := by decide +kernel
private theorem anSumZ2p738 : alIntSum 123 (fun i => anTermZ2 (738+i)) = 239350299269251925142445302 := by decide +kernel
private theorem anSumZ2p861 : alIntSum 123 (fun i => anTermZ2 (861+i)) = 435706891222121809870280054 := by decide +kernel
private theorem anSumZ2p984 : alIntSum 123 (fun i => anTermZ2 (984+i)) = 169416668243123424128098646 := by decide +kernel
private theorem anSumZ2p1107 : alIntSum 123 (fun i => anTermZ2 (1107+i)) = 308350778825169453945775965 := by decide +kernel
private theorem anSumZ2p1230 : alIntSum 123 (fun i => anTermZ2 (1230+i)) = 3057179124441816741678089795 := by decide +kernel
private theorem anSumZ2p1353 : alIntSum 123 (fun i => anTermZ2 (1353+i)) = 235395539741975438443532126 := by decide +kernel
private theorem anSumZ2p1476 : alIntSum 123 (fun i => anTermZ2 (1476+i)) = 92850028581954026332103531 := by decide +kernel
private theorem anSumZ2p1599 : alIntSum 123 (fun i => anTermZ2 (1599+i)) = 186730448829669531187810575 := by decide +kernel
private theorem anSumZ2p1722 : alIntSum 123 (fun i => anTermZ2 (1722+i)) = 77707433627477927930510525 := by decide +kernel
attribute [local irreducible] alIntSum in
private theorem anTotalZ2 : alIntSum 1845 (fun i => (alMasked 9 anWZ 1 i)^2) = 27263544010845123186949207553 :=
  (anIntAppend (g:=anTermZ2) (s:=1722) (r:=123) (anIntAppend (g:=anTermZ2) (s:=1599) (r:=123) (anIntAppend (g:=anTermZ2) (s:=1476) (r:=123) (anIntAppend (g:=anTermZ2) (s:=1353) (r:=123) (anIntAppend (g:=anTermZ2) (s:=1230) (r:=123) (anIntAppend (g:=anTermZ2) (s:=1107) (r:=123) (anIntAppend (g:=anTermZ2) (s:=984) (r:=123) (anIntAppend (g:=anTermZ2) (s:=861) (r:=123) (anIntAppend (g:=anTermZ2) (s:=738) (r:=123) (anIntAppend (g:=anTermZ2) (s:=615) (r:=123) (anIntAppend (g:=anTermZ2) (s:=492) (r:=123) (anIntAppend (g:=anTermZ2) (s:=369) (r:=123) (anIntAppend (g:=anTermZ2) (s:=246) (r:=123) (anIntAppend (g:=anTermZ2) (s:=123) (r:=123) (anIntAppend (g:=anTermZ2) (s:=0) (r:=123) (anEmpty anTermZ2) anSumZ2p0) anSumZ2p123) anSumZ2p246) anSumZ2p369) anSumZ2p492) anSumZ2p615) anSumZ2p738) anSumZ2p861) anSumZ2p984) anSumZ2p1107) anSumZ2p1230) anSumZ2p1353) anSumZ2p1476) anSumZ2p1599) anSumZ2p1722)

theorem anTest :
    ((1846-1)*(1846-2)*alD^2)*alUpper (1846-1) 9 anWitness.z <
      alLower (1846-1) 9 anWitness.x * alLower (1846-1) 1 anWitness.y := by
  change ((1846-1)*(1846-2)*alD^2) * alOff 1845 (alMasked 9 anWZ 1) <
    alOff 1845 (alMasked 9 anWX 0) * alOff 1845 (alMasked 1 anWY 0)
  simp only [alOff,anTotalX1,anTotalX2,anTotalY1,anTotalY2,anTotalZ1,anTotalZ2]
  decide +kernel

#print axioms anTest
end Pairing.Work.Growth
