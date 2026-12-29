import ABCases0
import ABCases1
import ABCases2
noncomputable section
namespace Pairing.Work.Growth
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem acTest18 : acCert 17 true = true := by decide +kernel

def acList : List ℕ := [30, 42, 50, 66, 70, 78, 98, 102, 110, 114, 130, 138, 154, 170, 174, 182, 186, 190, 222, 230, 238, 242, 246, 258, 266, 282, 286, 290, 310, 318, 322, 338, 354, 366, 370, 374, 402, 406, 410, 418, 426, 430, 434, 438, 442, 470, 474, 494, 498, 506, 518, 530, 534, 574, 578, 582, 590, 598, 602, 606, 610, 618, 638, 642, 646, 654, 658, 670, 678, 682, 710, 722, 730, 742, 754, 762, 782, 786, 790, 806, 814, 822, 826, 830, 834, 854, 874, 890, 894, 902, 906, 938, 942, 946, 962, 970, 978, 986, 994, 1002, 1010, 1022]

theorem acAll : acList.all (fun n => acCert (n-1) false) = true := by
  simp only [acList, List.all_cons, List.all_nil, Bool.and_eq_true, and_self, Nat.reduceSub,
    acTest30, acTest42, acTest50, acTest66, acTest70, acTest78, acTest98, acTest102, acTest110, acTest114, acTest130, acTest138, acTest154, acTest170, acTest174, acTest182, acTest186, acTest190, acTest222, acTest230, acTest238, acTest242, acTest246, acTest258, acTest266, acTest282, acTest286, acTest290, acTest310, acTest318, acTest322, acTest338, acTest354, acTest366, acTest370, acTest374, acTest402, acTest406, acTest410, acTest418, acTest426, acTest430, acTest434, acTest438, acTest442, acTest470, acTest474, acTest494, acTest498, acTest506, acTest518, acTest530, acTest534, acTest574, acTest578, acTest582, acTest590, acTest598, acTest602, acTest606, acTest610, acTest618, acTest638, acTest642, acTest646, acTest654, acTest658, acTest670, acTest678, acTest682, acTest710, acTest722, acTest730, acTest742, acTest754, acTest762, acTest782, acTest786, acTest790, acTest806, acTest814, acTest822, acTest826, acTest830, acTest834, acTest854, acTest874, acTest890, acTest894, acTest902, acTest906, acTest938, acTest942, acTest946, acTest962, acTest970, acTest978, acTest986, acTest994, acTest1002, acTest1010, acTest1022]

#print axioms acAll
end Pairing.Work.Growth
