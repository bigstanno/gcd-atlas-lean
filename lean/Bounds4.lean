import Finite4
noncomputable section
namespace Atlas.Euler
open Box
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
theorem bound_a0 : Box (zetaPos (2*(11/16))) (327049051633705289509/100000000000000000000) (327049084416259915975/100000000000000000000) := by
  rw [show (2*(11/16)) = (11/8:ℝ) by norm_num]
  have cert0 : powerB (32+1) 3 11 = (816663851689428179454491,816663851689428179454492) := by decide +kernel
  have w0 := powEval (n := 32) (s := (11/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (11/8) 32) (161198630877432902905792366484669/223027200000000000000000000000000) (578220692103106524058765183/800000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_a0.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b0 : Box (zetaPos (4*(11/16))) (126019426329140750812/100000000000000000000) (126019426361154964315/100000000000000000000) := by
  rw [show (4*(11/16)) = (11/4:ℝ) by norm_num]
  have cert0 : powerB (64+1) 2 11 = (1033923173212080999210,1033923173212080999211) := by decide +kernel
  have w0 := powEval (n := 64) (s := (11/4)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (11/4) 64) (383106413484990740568447091657/984256000000000000000000000000000) (9341632211488498475915237/24000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b0.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a1 : Box (zetaPos (2*(23/32))) (289383410038088925955/100000000000000000000) (289383434272526819720/100000000000000000000) := by
  rw [show (2*(23/32)) = (23/16:ℝ) by norm_num]
  have cert0 : powerB (40+1) 4 23 = (480422352992516158051073,480422352992516158051074) := by decide +kernel
  have w0 := powEval (n := 40) (s := (23/16)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (23/16) 40) (42934277822871409046816408248927447/94852939776000000000000000000000000) (83141011634571026699362439471/183680000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_a1.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b1 : Box (zetaPos (4*(23/32))) (122882561103377508389/100000000000000000000) (122882561120112210902/100000000000000000000) := by
  rw [show (4*(23/32)) = (23/8:ℝ) by norm_num]
  have cert0 : powerB (64+1) 3 23 = (613584103639643532258,613584103639643532259) := by decide +kernel
  have w0 := powEval (n := 64) (s := (23/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (23/8) 64) (466817676132432959336197257223/2163200000000000000000000000000000) (134659008137067088520156917/624000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b1.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a2 : Box (zetaPos (2*(3/4))) (261237522947646405947/100000000000000000000) (261237540829039838565/100000000000000000000) := by
  rw [show (2*(3/4)) = (3/2:ℝ) by norm_num]
  have cert0 : powerB (40+1) 1 3 = (380911614362453818351470,380911614362453818351471) := by decide +kernel
  have w0 := powEval (n := 40) (s := (3/2)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (3/2) 40) (6930996466376162463613934559963/22054720000000000000000000000000) (10307849196262362778409156731/32800000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_a2.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b2 : Box (zetaPos (4*(3/4))) (120205690310138692054/100000000000000000000) (120205690318869841192/100000000000000000000) := by
  rw [show (4*(3/4)) = (3:ℝ) by norm_num]
  have cert0 : powerB (80+1) 0 3 = (188167642315892074567,188167642315892074568) := by decide +kernel
  have w0 := powEval (n := 80) (s := (3)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (3) 80) (3280246160909677650010670891/42515280000000000000000000000000) (62495178204165655265897/810000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b2.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a3 : Box (zetaPos (2*(25/32))) (239436761811628952164/100000000000000000000) (239436774982519111820/100000000000000000000) := by
  rw [show (2*(25/32)) = (25/16:ℝ) by norm_num]
  have cert0 : powerB (40+1) 4 25 = (302012712465256481176828,302012712465256481176829) := by decide +kernel
  have w0 := powEval (n := 40) (s := (25/16)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (25/16) 40) (1373549763054875658301293990085619/6196838400000000000000000000000000) (523456587588019095100671797183/2361600000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_a3.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b3 : Box (zetaPos (4*(25/32))) (117904957463764250995/100000000000000000000) (117904957468311724505/100000000000000000000) := by
  rw [show (4*(25/32)) = (25/8:ℝ) by norm_num]
  have cert0 : powerB (80+1) 3 25 = (108638638943857505256,108638638943857505257) := by decide +kernel
  have w0 := powEval (n := 80) (s := (25/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (25/8) 80) (3234661592128698412923723449723/77094374400000000000000000000000000) (554640339466162847756424833/13219200000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b3.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a6 : Box (zetaPos (2*(13/16))) (222076342171688874595/100000000000000000000) (222076351857443650597/100000000000000000000) := by
  rw [show (2*(13/16)) = (13/8:ℝ) by norm_num]
  have cert0 : powerB (40+1) 3 13 = (239456280804895185532645,239456280804895185532646) := by decide +kernel
  have w0 := powEval (n := 40) (s := (13/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (13/8) 40) (6702734957834501401983003683799103/42345062400000000000000000000000000) (155755894315369305248415552899/984000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_a6.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b6 : Box (zetaPos (4*(13/16))) (115915198566375682440/100000000000000000000) (115915198568740368665/100000000000000000000) := by
  rw [show (4*(13/16)) = (13/4:ℝ) by norm_num]
  have cert0 : powerB (80+1) 2 13 = (62722547438630691522,62722547438630691523) := by decide +kernel
  have w0 := powEval (n := 80) (s := (13/4)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (13/4) 80) (51915850311804237075043481111/2267481600000000000000000000000000) (356075901809106435776071/15552000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b6.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a7 : Box (zetaPos (2*(27/32))) (207944123024486494892/100000000000000000000) (207944130136767181107/100000000000000000000) := by
  rw [show (2*(27/32)) = (27/16:ℝ) by norm_num]
  have cert0 : powerB (40+1) 4 27 = (189857274380491928031423,189857274380491928031424) := by decide +kernel
  have w0 := powEval (n := 40) (s := (27/16)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (27/16) 40) (141825140680640577207262871487897051/1242121830400000000000000000000000000) (41196062020654553196443517/360800000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_a7.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b7 : Box (zetaPos (4*(27/32))) (114185025991287236380/100000000000000000000) (114185025992515054229/100000000000000000000) := by
  rw [show (4*(27/32)) = (27/8:ℝ) by norm_num]
  have cert0 : powerB (80+1) 3 27 = (36212879647952501752,36212879647952501753) := by decide +kernel
  have w0 := powEval (n := 80) (s := (27/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (27/8) 80) (359960419133973946725655466099/28721433600000000000000000000000000) (6857958934849596829481387/547200000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b7.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a8 : Box (zetaPos (2*(7/8))) (196232006468205705659/100000000000000000000) (196232011683612123506/100000000000000000000) := by
  rw [show (2*(7/8)) = (7/4:ℝ) by norm_num]
  have cert0 : powerB (40+1) 2 7 = (150531798598170307555256,150531798598170307555257) := by decide +kernel
  have w0 := powEval (n := 40) (s := (7/4)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (7/4) 40) (10989694551446575262259104484463/132328320000000000000000000000000) (217919867103951215237493717/2624000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_a8.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b8 : Box (zetaPos (4*(7/8))) (112673386731281236453/100000000000000000000) (112673386731917882745/100000000000000000000) := by
  rw [show (4*(7/8)) = (7/2:ℝ) by norm_num]
  have cert0 : powerB (80+1) 1 7 = (20907515812876897174,20907515812876897175) := by decide +kernel
  have w0 := powEval (n := 80) (s := (7/2)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (7/2) 80) (9749211033983285277352628521/1417176000000000000000000000000000) (267468177192869115408001/38880000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b8.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a9 : Box (zetaPos (2*(29/32))) (186380537478637977344/100000000000000000000) (186380541298196123645/100000000000000000000) := by
  rw [show (2*(29/32)) = (29/16:ℝ) by norm_num]
  have cert0 : powerB (48+1) 4 29 = (86401166307190626040167,86401166307190626040168) := by decide +kernel
  have w0 := powEval (n := 48) (s := (29/16)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (29/16) 48) (131659310123970570556905962988903299/2505829580800000000000000000000000000) (80325015086783233662721440421/1528800000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_a9.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b9 : Box (zetaPos (4*(29/32))) (111347103587571216710/100000000000000000000) (111347103587900908540/100000000000000000000) := by
  rw [show (4*(29/32)) = (29/8:ℝ) by norm_num]
  have cert0 : powerB (80+1) 3 29 = (12070959882650833917,12070959882650833918) := by decide +kernel
  have w0 := powEval (n := 80) (s := (29/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (29/8) 80) (64091475618944913599862974359/16930529280000000000000000000000000) (2060555100328086627721313/544320000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b9.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a10 : Box (zetaPos (2*(15/16))) (177990103749143191432/100000000000000000000) (177990106543110915280/100000000000000000000) := by
  rw [show (2*(15/16)) = (15/8:ℝ) by norm_num]
  have cert0 : powerB (48+1) 3 15 = (67745795989078956401967,67745795989078956401968) := by decide +kernel
  have w0 := powEval (n := 48) (s := (15/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (15/8) 48) (922302501761365129277745309413181/24094515200000000000000000000000000) (53589948993253824110224633/1400000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_a10.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b10 : Box (zetaPos (4*(15/16))) (110179086574491919665/100000000000000000000) (110179086574662449922/100000000000000000000) := by
  rw [show (4*(15/16)) = (15/4:ℝ) by norm_num]
  have cert0 : powerB (80+1) 2 15 = (6969171937625632391,6969171937625632392) := by decide +kernel
  have w0 := powEval (n := 80) (s := (15/4)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (15/4) 80) (312454885079400124327238866907/149653785600000000000000000000000000) (124018447305196602558421/59400000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b10.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a11 : Box (raw (9/16)) (1463296566612414192046/100000000000000000000) (1463296930644897636176/100000000000000000000) := by
  have cert0 : powerB (32+1) 4 9 = (13990586109138570173501096,13990586109138570173501098) := by decide +kernel
  have w0 := powEval (n := 32) (s := (9/16)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (32+1) 4 25 = (423957154822380914348518,423957154822380914348519) := by decide +kernel
  have w1 := powEval (n := 32) (s := ((9/16)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((9/16)+1) 32) (1477030791308882318705603331394507/5887918080000000000000000000000000) (31788731425736943338766303139/126720000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (32+1) 3 9 = (1957364996772211157700315,1957364996772211157700316) := by decide +kernel
  have w2 := powEval (n := 32) (s := (2*(9/16))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(9/16)) 32) (56450803678016914833856661523917/10903552000000000000000000000000) (828365763747621453807672369/160000000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (32+1) 3 17 = (59314090811279125990918,59314090811279125990919) := by decide +kernel
  have w3 := powEval (n := 32) (s := (2*(9/16)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(9/16)+1) 32) (5920875580711873756025761858757/334540800000000000000000000000000) (5606901690299404500795582151/316800000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (32+1) 3 25 = (1797396691250882605785,1797396691250882605786) := by decide +kernel
  have w4 := powEval (n := 32) (s := (2*(9/16)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(9/16)+2) 32) (3974158540398337641533295503/13787136000000000000000000000000) (155242050921684356103039713/538560000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a11.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a11.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b11 : Box (zetaPos (2*(9/16)+1)) (154154563795017592919/100000000000000000000) (154154564586641781343/100000000000000000000) := by
  rw [show (2*(9/16)+1) = (17/8:ℝ) by norm_num]
  have cert0 : powerB (48+1) 3 17 = (25605504079602847364279,25605504079602847364280) := by decide +kernel
  have w0 := powEval (n := 48) (s := (17/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (17/8) 48) (349487870178058936853462637216629/30978662400000000000000000000000000) (132671291942050876547973547/11760000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b11.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a12 : Box (raw (5/8)) (676380572440967790509/100000000000000000000) (676380799847014071664/100000000000000000000) := by
  have cert0 : powerB (32+1) 3 5 = (11244205846098673253401496,11244205846098673253401497) := by decide +kernel
  have w0 := powEval (n := 32) (s := (5/8)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (32+1) 3 13 = (340733510487838583436408,340733510487838583436409) := by decide +kernel
  have w1 := powEval (n := 32) (s := ((5/8)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((5/8)+1) 32) (278487517590892900417290950866313/1533312000000000000000000000000000) (26153991822251833274813387803/144000000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (32+1) 2 5 = (1264321651094395804614916,1264321651094395804614917) := by decide +kernel
  have w2 := powEval (n := 32) (s := (2*(5/8))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(5/8)) 32) (8562350661927176348442891401537/5111040000000000000000000000000) (53072429947989452690320370909/31680000000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (32+1) 2 9 = (38312777305890781958027,38312777305890781958028) := by decide +kernel
  have w3 := powEval (n := 32) (s := (2*(5/8)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(5/8)+1) 32) (15805819155385017988663593161461/1533312000000000000000000000000000) (226782907067894011105057239/22000000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (32+1) 2 13 = (1160993251693660059334,1160993251693660059335) := by decide +kernel
  have w4 := powEval (n := 32) (s := (2*(5/8)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(5/8)+2) 32) (7367312185879011530485626253/41817600000000000000000000000000) (5581358958192101369247079/31680000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a12.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a12.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b12 : Box (zetaPos (2*(5/8)+1)) (146021186336469059238/100000000000000000000) (146021186755564217816/100000000000000000000) := by
  rw [show (2*(5/8)+1) = (9/4:ℝ) by norm_num]
  have cert0 : powerB (64+1) 2 9 = (8335755114374523487025,8335755114374523487026) := by decide +kernel
  have w0 := powEval (n := 64) (s := (9/4)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (9/4) 64) (94672688189179524716073510069/21632000000000000000000000000000) (227578618255096052981040339/52000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b12.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a13 : Box (raw (21/32)) (521976969872851441547/100000000000000000000) (521977152095461387418/100000000000000000000) := by
  have cert0 : powerB (32+1) 5 21 = (10080341073985790597770034,10080341073985790597770036) := by decide +kernel
  have w0 := powEval (n := 32) (s := (21/32)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (32+1) 5 53 = (305464881029872442356667,305464881029872442356668) := by decide +kernel
  have w1 := powEval (n := 32) (s := ((21/32)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((21/32)+1) 32) (8119841174471883255865947805398451/52337049600000000000000000000000000) (114683404013567527396574880863/739200000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (32+1) 4 21 = (1016132761678850022341287,1016132761678850022341288) := by decide +kernel
  have w2 := powEval (n := 32) (s := (2*(21/32))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(21/32)) 32) (317403032771109786068536679617835363/294395904000000000000000000000000000) (12937806465407149845253619101/12000000000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (32+1) 4 37 = (30791901869056061283069,30791901869056061283070) := by decide +kernel
  have w3 := powEval (n := 32) (s := (2*(21/32)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(21/32)+1) 32) (361674433564386823763657884458947/45794918400000000000000000000000000) (3502797460108397268984322297/443520000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (32+1) 4 53 = (933087935425941251002,933087935425941251003) := by decide +kernel
  have w4 := powEval (n := 32) (s := (2*(21/32)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(21/32)+2) 32) (1201642292377856968203923734469/8714118758400000000000000000000000) (646552492951536933821245751/4688640000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a13.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a13.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b13 : Box (zetaPos (2*(21/32)+1)) (142583139993810641048/100000000000000000000) (142583140298387475991/100000000000000000000) := by
  rw [show (2*(21/32)+1) = (37/16:ℝ) by norm_num]
  have cert0 : powerB (64+1) 4 37 = (6421520343765438095443,6421520343765438095444) := by decide +kernel
  have w0 := powEval (n := 64) (s := (37/16)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (37/16) 64) (4336322161787627153868800574480713/1349836800000000000000000000000000000) (539696553800990403088550683/168000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b13.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a14 : Box (raw (11/16)) (420391423488342555824/100000000000000000000) (420391571196121441875/100000000000000000000) := by
  have cert0 : powerB (32+1) 4 11 = (9036945566337268690223698,9036945566337268690223699) := by decide +kernel
  have w0 := powEval (n := 32) (s := (11/16)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (32+1) 4 27 = (273846835343553596673445,273846835343553596673446) := by decide +kernel
  have w1 := powEval (n := 32) (s := ((11/16)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((11/16)+1) 32) (173794696649010126386031442192631/1308426240000000000000000000000000) (4675523943238162332804080281/35200000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (32+1) 3 11 = (816663851689428179454491,816663851689428179454492) := by decide +kernel
  have w2 := powEval (n := 32) (s := (2*(11/16))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(11/16)) 32) (161198630877432902905792366484669/223027200000000000000000000000000) (578220692103106524058765183/800000000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (32+1) 3 19 = (24747389445134187256196,24747389445134187256197) := by decide +kernel
  have w3 := powEval (n := 32) (s := (2*(11/16)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(11/16)+1) 32) (743910789458565593285006639761/122664960000000000000000000000000) (128084238638199508508990273/21120000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (32+1) 3 27 = (749920892276793553218,749920892276793553219) := by decide +kernel
  have w4 := powEval (n := 32) (s := (2*(11/16)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(11/16)+2) 32) (279706335937626409421081942799/2589593600000000000000000000000000) (72239129632131246188033051/668800000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a14.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a14.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b14 : Box (zetaPos (2*(11/16)+1)) (139487235661442705705/100000000000000000000) (139487235882631817178/100000000000000000000) := by
  rw [show (2*(11/16)+1) = (19/8:ℝ) by norm_num]
  have cert0 : powerB (64+1) 3 19 = (4946873193801536388748,4946873193801536388749) := by decide +kernel
  have w0 := powEval (n := 64) (s := (19/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (19/8) 64) (219327133413571592958245275060153/92801280000000000000000000000000000) (16222424723755998524179869421/6864000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b14.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a15 : Box (raw (23/32)) (348834341697219355700/100000000000000000000) (348834463096229298966/100000000000000000000) := by
  have cert0 : powerB (40+1) 5 23 = (6931250630243550484990036,6931250630243550484990038) := by decide +kernel
  have w0 := powEval (n := 40) (s := (23/32)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (40+1) 5 55 = (169054893420574402072927,169054893420574402072928) := by decide +kernel
  have w1 := powEval (n := 40) (s := ((23/32)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((23/32)+1) 40) (6064020337871767621030011279320202497/62331931852800000000000000000000000000) (110088805460783600884443887771/1131600000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (40+1) 4 23 = (480422352992516158051073,480422352992516158051074) := by decide +kernel
  have w2 := powEval (n := 40) (s := (2*(23/32))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(23/32)) 40) (42934277822871409046816408248927447/94852939776000000000000000000000000) (83141011634571026699362439471/183680000000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (40+1) 4 39 = (11717618365671125806123,11717618365671125806124) := by decide +kernel
  have w3 := powEval (n := 40) (s := (2*(23/32)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(23/32)+1) 40) (8833556429511861314116552140205447/2597163827200000000000000000000000000) (5131786621932906484639584889/1508800000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (40+1) 4 55 = (285795569894417702588,285795569894417702589) := by decide +kernel
  have w4 := powEval (n := 40) (s := (2*(23/32)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(23/32)+2) 40) (54521149256747770001048209247899/1100971622400000000000000000000000000) (168926807005722873169594901/3411200000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a15.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a15.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b15 : Box (zetaPos (2*(23/32)+1)) (136688308865786989614/100000000000000000000) (136688309026307213436/100000000000000000000) := by
  rw [show (2*(23/32)+1) = (39/16:ℝ) by norm_num]
  have cert0 : powerB (64+1) 4 39 = (3810866132240987729720,3810866132240987729721) := by decide +kernel
  have w0 := powEval (n := 64) (s := (39/16)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (39/16) 64) (6935043816650512684305980493271/3980288000000000000000000000000000) (1282367886097489094014305663/736000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b15.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a16 : Box (raw (3/4)) (295933430405634943652/100000000000000000000) (295933531875529376275/100000000000000000000) := by
  have cert0 : powerB (40+1) 2 3 = (6171803742524982609765512,6171803742524982609765513) := by decide +kernel
  have w0 := powEval (n := 40) (s := (3/4)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (40+1) 2 7 = (150531798598170307555256,150531798598170307555257) := by decide +kernel
  have w1 := powEval (n := 40) (s := ((3/4)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((3/4)+1) 40) (10989694551446575262259104484463/132328320000000000000000000000000) (217919867103951215237493717/2624000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (40+1) 1 3 = (380911614362453818351470,380911614362453818351471) := by decide +kernel
  have w2 := powEval (n := 40) (s := (2*(3/4))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(3/4)) 40) (6930996466376162463613934559963/22054720000000000000000000000000) (10307849196262362778409156731/32800000000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (40+1) 1 5 = (9290527179572044350035,9290527179572044350036) := by decide +kernel
  have w3 := powEval (n := 40) (s := (2*(3/4)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(3/4)+1) 40) (114081614483318187731104707173/44109440000000000000000000000000) (21207950919168084240044679/8200000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (40+1) 1 7 = (226598223892001081708,226598223892001081709) := by decide +kernel
  have w4 := powEval (n := 40) (s := (2*(3/4)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(3/4)+2) 40) (31685174526800549525966514529/827052000000000000000000000000000) (6283040019336108659933249/164000000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a16.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a16.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b16 : Box (zetaPos (2*(3/4)+1)) (134148725647481814282/100000000000000000000) (134148725763897136110/100000000000000000000) := by
  rw [show (2*(3/4)+1) = (5/2:ℝ) by norm_num]
  have cert0 : powerB (64+1) 1 5 = (2935733363058188312195,2935733363058188312196) := by decide +kernel
  have w0 := powEval (n := 64) (s := (5/2)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (5/2) 64) (45237936069295983297312965681/35152000000000000000000000000000) (3346002100545570128825391/2600000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b16.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a17 : Box (raw (25/32)) (255386742917405998819/100000000000000000000) (255386829513637328158/100000000000000000000) := by
  have cert0 : powerB (40+1) 5 25 = (5495568327891633822451050,5495568327891633822451051) := by decide +kernel
  have w0 := powEval (n := 40) (s := (25/32)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (40+1) 5 57 = (134038251899795946889050,134038251899795946889051) := by decide +kernel
  have w1 := powEval (n := 40) (s := ((25/32)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((25/32)+1) 40) (32077587708218228959598594104405689/451680665600000000000000000000000000) (931760340207088434797840463001/13120000000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (40+1) 4 25 = (302012712465256481176828,302012712465256481176829) := by decide +kernel
  have w2 := powEval (n := 40) (s := (2*(25/32))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(25/32)) 40) (1373549763054875658301293990085619/6196838400000000000000000000000000) (523456587588019095100671797183/2361600000000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (40+1) 4 41 = (7366163718664792223825,7366163718664792223826) := by decide +kernel
  have w3 := powEval (n := 40) (s := (2*(25/32)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(25/32)+1) 40) (16277790026658599418089761172591/8262451200000000000000000000000000) (157607666618505005219685067/80000000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (40+1) 4 57 = (179662529723531517654,179662529723531517655) := by decide +kernel
  have w4 := powEval (n := 40) (s := (2*(25/32)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(25/32)+2) 40) (1674444032934542482765227014319/56460083200000000000000000000000000) (311283298998990707489053/10496000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a17.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a17.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b17 : Box (zetaPos (2*(25/32)+1)) (131836876748823908012/100000000000000000000) (131836876833199923098/100000000000000000000) := by
  rw [show (2*(25/32)+1) = (41/16:ℝ) by norm_num]
  have cert0 : powerB (64+1) 4 41 = (2261567339261218249794,2261567339261218249795) := by decide +kernel
  have w0 := powEval (n := 64) (s := (41/16)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (41/16) 64) (16478286103135533344523219043377/17305600000000000000000000000000000) (237667659369493573627306591/249600000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b17.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a20 : Box (raw (13/16)) (223424732749001229689/100000000000000000000) (223424808625911278601/100000000000000000000) := by
  have cert0 : powerB (40+1) 4 13 = (4893427028217496425004137,4893427028217496425004138) := by decide +kernel
  have w0 := powEval (n := 40) (s := (13/16)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (40+1) 4 29 = (119351878737012107926930,119351878737012107926931) := by decide +kernel
  have w1 := powEval (n := 40) (s := ((13/16)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((13/16)+1) 40) (26787926563034982891481213113285851/440388648960000000000000000000000000) (622488913647549398825219004187/10233600000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (40+1) 3 13 = (239456280804895185532645,239456280804895185532646) := by decide +kernel
  have w2 := powEval (n := 40) (s := (2*(13/16))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(13/16)) 40) (6702734957834501401983003683799103/42345062400000000000000000000000000) (155755894315369305248415552899/984000000000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (40+1) 3 21 = (5840397092802321598357,5840397092802321598358) := by decide +kernel
  have w3 := powEval (n := 40) (s := (2*(13/16)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(13/16)+1) 40) (275809465013736965921128213082489/183495270400000000000000000000000000) (256367150587104307720723589/170560000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (40+1) 3 29 = (142448709580544429228,142448709580544429229) := by decide +kernel
  have w4 := powEval (n := 40) (s := (2*(13/16)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(13/16)+2) 40) (113486149450355560048515018217/4940257280000000000000000000000000) (4219473226485306538192209/183680000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a20.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a20.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b20 : Box (zetaPos (2*(13/16)+1)) (129726019280887292713/100000000000000000000) (129726019342005336674/100000000000000000000) := by
  rw [show (2*(13/16)+1) = (21/8:ℝ) by norm_num]
  have cert0 : powerB (64+1) 3 21 = (1742217768947870738146,1742217768947870738147) := by decide +kernel
  have w0 := powEval (n := 64) (s := (21/8)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (21/8) 64) (19844192532551699889825878475097/28121600000000000000000000000000000) (11290509260042405082820793/16000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b20.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a21 : Box (raw (27/32)) (197657202000559625102/100000000000000000000) (197657270824845517257/100000000000000000000) := by
  have cert0 : powerB (40+1) 5 27 = (4357261460831699138207172,4357261460831699138207173) := by decide +kernel
  have w0 := powEval (n := 40) (s := (27/32)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (40+1) 5 59 = (106274669776382905809931,106274669776382905809932) := by decide +kernel
  have w1 := powEval (n := 40) (s := ((27/32)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((27/32)+1) 40) (31039882658948029795740495234439967/594896486400000000000000000000000000) (36966342017010033095388674533/708480000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (40+1) 4 27 = (189857274380491928031423,189857274380491928031424) := by decide +kernel
  have w2 := powEval (n := 40) (s := (2*(27/32))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(27/32)) 40) (141825140680640577207262871487897051/1242121830400000000000000000000000000) (41196062020654553196443517/360800000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (40+1) 4 43 = (4630665228792486049546,4630665228792486049547) := by decide +kernel
  have w3 := powEval (n := 40) (s := (2*(27/32)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(27/32)+1) 40) (350154855458826569531214804516133/304884449280000000000000000000000000) (1627359312019772164878351757/1416960000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (40+1) 4 59 = (112943054360792342671,112943054360792342672) := by decide +kernel
  have w4 := powEval (n := 40) (s := (2*(27/32)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(27/32)+2) 40) (259337224474742050795484041139777/14566701465600000000000000000000000000) (37665216843139994718692689/2115600000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a21.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a21.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b21 : Box (zetaPos (2*(27/32)+1)) (127793375783342070472/100000000000000000000) (127793375827588029603/100000000000000000000) := by
  rw [show (2*(27/32)+1) = (43/16:ℝ) by norm_num]
  have cert0 : powerB (64+1) 4 43 = (1342132379498033968231,1342132379498033968232) := by decide +kernel
  have w0 := powEval (n := 64) (s := (43/16)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (43/16) 64) (254500175479985699847842376079579/485941248000000000000000000000000000) (735311885790471185870067463/1404000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b21.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_a22 : Box (raw (7/8)) (176497160917641354127/100000000000000000000) (176497226406891509002/100000000000000000000) := by
  have cert0 : powerB (40+1) 3 7 = (3879842762254294082583361,3879842762254294082583363) := by decide +kernel
  have w0 := powEval (n := 40) (s := (7/8)) (by norm_num [dyadic]) cert0
  have cert1 : powerB (40+1) 3 15 = (94630311274494977623984,94630311274494977623985) := by decide +kernel
  have w1 := powEval (n := 40) (s := ((7/8)+1)) (by norm_num [dyadic]) cert1
  have z1 : Box (Z ((7/8)+1) 40) (276764292179626364856117232321063/6175321600000000000000000000000000) (1176019545225375970064611073/26240000000000000000000000000) := by
    apply zEval (by norm_num) w1 <;> norm_num [bot,top,atN,D]
  have cert2 : powerB (40+1) 2 7 = (150531798598170307555256,150531798598170307555257) := by decide +kernel
  have w2 := powEval (n := 40) (s := (2*(7/8))) (by norm_num [dyadic]) cert2
  have z2 : Box (Z (2*(7/8)) 40) (10989694551446575262259104484463/132328320000000000000000000000000) (217919867103951215237493717/2624000000000000000000000000) := by
    apply zEval (by norm_num) w2 <;> norm_num [bot,top,atN,D]
  have cert3 : powerB (40+1) 2 11 = (3671507282882202623298,3671507282882202623299) := by decide +kernel
  have w3 := powEval (n := 40) (s := (2*(7/8)+1)) (by norm_num [dyadic]) cert3
  have z3 : Box (Z (2*(7/8)+1) 40) (5426516210326405368060002209021/6175321600000000000000000000000000) (1210558366790071202346276383/1377600000000000000000000000000) := by
    apply zEval (by norm_num) w3 <;> norm_num [bot,top,atN,D]
  have cert4 : powerB (40+1) 2 15 = (89548958119078112763,89548958119078112764) := by decide +kernel
  have w4 := powEval (n := 40) (s := (2*(7/8)+2)) (by norm_num [dyadic]) cert4
  have z4 : Box (Z (2*(7/8)+2) 40) (267937223669202043229990460351/19408153600000000000000000000000000) (2490513235968270702664177/180400000000000000000000000000) := by
    apply zEval (by norm_num) w4 <;> norm_num [bot,top,atN,D]
  have u := negRange finite_a22.1 w0 (by norm_num [top,atN]) (by norm_num [bot,top,atN])
  have h := boundRaw (by norm_num [strip]) finite_a22.2 u z1 z2 z3 z4
    (by norm_num [D,top,atN]) (by norm_num [D,bot,top,atN]) (by norm_num)
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
theorem bound_b22 : Box (zetaPos (2*(7/8)+1)) (126019426329140750812/100000000000000000000) (126019426361154964315/100000000000000000000) := by
  rw [show (2*(7/8)+1) = (11/4:ℝ) by norm_num]
  have cert0 : powerB (64+1) 2 11 = (1033923173212080999210,1033923173212080999211) := by decide +kernel
  have w0 := powEval (n := 64) (s := (11/4)) (by norm_num [dyadic]) cert0
  have z0 : Box (Z (11/4) 64) (383106413484990740568447091657/984256000000000000000000000000000) (9341632211488498475915237/24000000000000000000000000000) := by
    apply zEval (by norm_num) w0 <;> norm_num [bot,top,atN,D]
  have h := zJoin finite_b22.1 z0
  exact ⟨le_trans (by norm_num [D,bot,top,atN]) h.lower,h.upper.trans (by norm_num [D,bot,top,atN])⟩
end Atlas.Euler
