import Powers
noncomputable section
namespace Atlas
open Box Set
structure SeriesBounds : Prop where
  a0 : Box (zetaPos (2*(11/16))) (327049051633705289509/100000000000000000000) (327049084416259915975/100000000000000000000)
  b0 : Box (zetaPos (4*(11/16))) (126019426329140750812/100000000000000000000) (126019426361154964315/100000000000000000000)
  a1 : Box (zetaPos (2*(23/32))) (289383410038088925955/100000000000000000000) (289383434272526819720/100000000000000000000)
  b1 : Box (zetaPos (4*(23/32))) (122882561103377508389/100000000000000000000) (122882561120112210902/100000000000000000000)
  a2 : Box (zetaPos (2*(3/4))) (261237522947646405947/100000000000000000000) (261237540829039838565/100000000000000000000)
  b2 : Box (zetaPos (4*(3/4))) (120205690310138692054/100000000000000000000) (120205690318869841192/100000000000000000000)
  a3 : Box (zetaPos (2*(25/32))) (239436761811628952164/100000000000000000000) (239436774982519111820/100000000000000000000)
  b3 : Box (zetaPos (4*(25/32))) (117904957463764250995/100000000000000000000) (117904957468311724505/100000000000000000000)
  a4 : Box (zetaPos (2*(27737560827/34359738368))) (224730502561397847986/100000000000000000000) (224730502562581569709/100000000000000000000)
  b4 : Box (zetaPos (4*(27737560827/34359738368))) (116228913040514269386/100000000000000000000) (116228913040514270524/100000000000000000000)
  a5 : Box (zetaPos (2*(27737560833/34359738368))) (224730502471245482680/100000000000000000000) (224730502472429204399/100000000000000000000)
  b5 : Box (zetaPos (4*(27737560833/34359738368))) (116228913029917802879/100000000000000000000) (116228913029917804017/100000000000000000000)
  a6 : Box (zetaPos (2*(13/16))) (222076342171688874595/100000000000000000000) (222076351857443650597/100000000000000000000)
  b6 : Box (zetaPos (4*(13/16))) (115915198566375682440/100000000000000000000) (115915198568740368665/100000000000000000000)
  a7 : Box (zetaPos (2*(27/32))) (207944123024486494892/100000000000000000000) (207944130136767181107/100000000000000000000)
  b7 : Box (zetaPos (4*(27/32))) (114185025991287236380/100000000000000000000) (114185025992515054229/100000000000000000000)
  a8 : Box (zetaPos (2*(7/8))) (196232006468205705659/100000000000000000000) (196232011683612123506/100000000000000000000)
  b8 : Box (zetaPos (4*(7/8))) (112673386731281236453/100000000000000000000) (112673386731917882745/100000000000000000000)
  a9 : Box (zetaPos (2*(29/32))) (186380537478637977344/100000000000000000000) (186380541298196123645/100000000000000000000)
  b9 : Box (zetaPos (4*(29/32))) (111347103587571216710/100000000000000000000) (111347103587900908540/100000000000000000000)
  a10 : Box (zetaPos (2*(15/16))) (177990103749143191432/100000000000000000000) (177990106543110915280/100000000000000000000)
  b10 : Box (zetaPos (4*(15/16))) (110179086574491919665/100000000000000000000) (110179086574662449922/100000000000000000000)
  a11 : Box (raw (9/16)) (1463296566612414192046/100000000000000000000) (1463296930644897636176/100000000000000000000)
  b11 : Box (zetaPos (2*(9/16)+1)) (154154563795017592919/100000000000000000000) (154154564586641781343/100000000000000000000)
  a12 : Box (raw (5/8)) (676380572440967790509/100000000000000000000) (676380799847014071664/100000000000000000000)
  b12 : Box (zetaPos (2*(5/8)+1)) (146021186336469059238/100000000000000000000) (146021186755564217816/100000000000000000000)
  a13 : Box (raw (21/32)) (521976969872851441547/100000000000000000000) (521977152095461387418/100000000000000000000)
  b13 : Box (zetaPos (2*(21/32)+1)) (142583139993810641048/100000000000000000000) (142583140298387475991/100000000000000000000)
  a14 : Box (raw (11/16)) (420391423488342555824/100000000000000000000) (420391571196121441875/100000000000000000000)
  b14 : Box (zetaPos (2*(11/16)+1)) (139487235661442705705/100000000000000000000) (139487235882631817178/100000000000000000000)
  a15 : Box (raw (23/32)) (348834341697219355700/100000000000000000000) (348834463096229298966/100000000000000000000)
  b15 : Box (zetaPos (2*(23/32)+1)) (136688308865786989614/100000000000000000000) (136688309026307213436/100000000000000000000)
  a16 : Box (raw (3/4)) (295933430405634943652/100000000000000000000) (295933531875529376275/100000000000000000000)
  b16 : Box (zetaPos (2*(3/4)+1)) (134148725647481814282/100000000000000000000) (134148725763897136110/100000000000000000000)
  a17 : Box (raw (25/32)) (255386742917405998819/100000000000000000000) (255386829513637328158/100000000000000000000)
  b17 : Box (zetaPos (2*(25/32)+1)) (131836876748823908012/100000000000000000000) (131836876833199923098/100000000000000000000)
  a18 : Box (raw (27737560827/34359738368)) (228290411909268446518/100000000000000000000) (228290411917222949908/100000000000000000000)
  b18 : Box (zetaPos (2*(27737560827/34359738368)+1)) (130066349635709354807/100000000000000000000) (130066349635709588802/100000000000000000000)
  a19 : Box (raw (27737560833/34359738368)) (228290411743865851869/100000000000000000000) (228290411751820355244/100000000000000000000)
  b19 : Box (zetaPos (2*(27737560833/34359738368)+1)) (130066349624263429572/100000000000000000000) (130066349624263663568/100000000000000000000)
  a20 : Box (raw (13/16)) (223424732749001229689/100000000000000000000) (223424808625911278601/100000000000000000000)
  b20 : Box (zetaPos (2*(13/16)+1)) (129726019280887292713/100000000000000000000) (129726019342005336674/100000000000000000000)
  a21 : Box (raw (27/32)) (197657202000559625102/100000000000000000000) (197657270824845517257/100000000000000000000)
  b21 : Box (zetaPos (2*(27/32)+1)) (127793375783342070472/100000000000000000000) (127793375827588029603/100000000000000000000)
  a22 : Box (raw (7/8)) (176497160917641354127/100000000000000000000) (176497226406891509002/100000000000000000000)
  b22 : Box (zetaPos (2*(7/8)+1)) (126019426329140750812/100000000000000000000) (126019426361154964315/100000000000000000000)
set_option maxHeartbeats 2000000 in
lemma check0 (b : SeriesBounds) : 104249/1000 ≤ numerator (11/16) := by
  have x := d10
  have a := b.a0
  have z := b.b0
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact le_trans (by norm_num) h.lower
set_option maxHeartbeats 2000000 in
lemma check1 (b : SeriesBounds) : numerator (23/32) ≤ 77092/1000 ∧ 77091/1000 ≤ numerator (23/32) := by
  have x := d13
  have a := b.a1
  have z := b.b1
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact ⟨h.upper.trans (by norm_num), le_trans (by norm_num) h.lower⟩
set_option maxHeartbeats 2000000 in
lemma check2 (b : SeriesBounds) : numerator (3/4) ≤ 60220/1000 ∧ 60219/1000 ≤ numerator (3/4) := by
  have x := d8
  have a := b.a2
  have z := b.b2
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact ⟨h.upper.trans (by norm_num), le_trans (by norm_num) h.lower⟩
set_option maxHeartbeats 2000000 in
lemma check3 (b : SeriesBounds) : numerator (25/32) ≤ 48999/1000 ∧ 48998/1000 ≤ numerator (25/32) := by
  have x := d14
  have a := b.a3
  have z := b.b3
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact ⟨h.upper.trans (by norm_num), le_trans (by norm_num) h.lower⟩
set_option maxHeartbeats 2000000 in
lemma check4 (b : SeriesBounds) : 422808762537/10000000000 ≤ numerator (27737560827/34359738368) := by
  have x := d45
  have a := b.a4
  have z := b.b4
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact le_trans (by norm_num) h.lower
set_option maxHeartbeats 2000000 in
lemma check5 (b : SeriesBounds) : numerator (27737560833/34359738368) ≤ 422808762189/10000000000 := by
  have x := d77
  have a := b.a5
  have z := b.b5
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact h.upper.trans (by norm_num)
set_option maxHeartbeats 2000000 in
lemma check6 (b : SeriesBounds) : numerator (13/16) ≤ 41139/1000 ∧ 41138/1000 ≤ numerator (13/16) := by
  have x := d78
  have a := b.a6
  have z := b.b6
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact ⟨h.upper.trans (by norm_num), le_trans (by norm_num) h.lower⟩
set_option maxHeartbeats 2000000 in
lemma check7 (b : SeriesBounds) : numerator (27/32) ≤ 35403/1000 ∧ 35402/1000 ≤ numerator (27/32) := by
  have x := d15
  have a := b.a7
  have z := b.b7
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact ⟨h.upper.trans (by norm_num), le_trans (by norm_num) h.lower⟩
set_option maxHeartbeats 2000000 in
lemma check8 (b : SeriesBounds) : numerator (7/8) ≤ 31079/1000 ∧ 31078/1000 ≤ numerator (7/8) := by
  have x := d11
  have a := b.a8
  have z := b.b8
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact ⟨h.upper.trans (by norm_num), le_trans (by norm_num) h.lower⟩
set_option maxHeartbeats 2000000 in
lemma check9 (b : SeriesBounds) : numerator (29/32) ≤ 27729/1000 ∧ 27728/1000 ≤ numerator (29/32) := by
  have x := d79
  have a := b.a9
  have z := b.b9
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact ⟨h.upper.trans (by norm_num), le_trans (by norm_num) h.lower⟩
set_option maxHeartbeats 2000000 in
lemma check10 (b : SeriesBounds) : numerator (15/16) ≤ 25077/1000 := by
  have x := d80
  have a := b.a10
  have z := b.b10
  have i := point 1
  have u := x.mul x (by norm_num) (by norm_num)
  have v := i.div u (by norm_num) (by norm_num)
  have t := ((i.sub u).mul ((point 3).sub u) (by norm_num) (by norm_num)).div (i.add u) (by norm_num) (by norm_num)
  have p := ((a.mul a (by norm_num) (by norm_num)).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := ((p.mul (v.add t) (by norm_num) (by norm_num)).add ((point 3).mul a (by norm_num) (by norm_num))).sub (a.mul (u.add v) (by norm_num) (by norm_num))
  simp only [cEq]
  exact h.upper.trans (by norm_num)
set_option maxHeartbeats 2000000 in
lemma check11 (b : SeriesBounds) : denominator (9/16) ≤ 94 := by
  have x := d4
  have a := b.a11
  have z := b.b11
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (9/16))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact h.upper.trans (by norm_num)
set_option maxHeartbeats 2000000 in
lemma check12 (b : SeriesBounds) : denominator (5/8) ≤ 54119/1000 := by
  have x := d5
  have a := b.a12
  have z := b.b12
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (5/8))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact h.upper.trans (by norm_num)
set_option maxHeartbeats 2000000 in
lemma check13 (b : SeriesBounds) : 47082/1000 ≤ denominator (21/32) ∧ denominator (21/32) ≤ 47083/1000 := by
  have x := d7
  have a := b.a13
  have z := b.b13
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (21/32))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact ⟨le_trans (by norm_num) h.lower, h.upper.trans (by norm_num)⟩
set_option maxHeartbeats 2000000 in
lemma check14 (b : SeriesBounds) : 43040/1000 ≤ denominator (11/16) ∧ denominator (11/16) ≤ 43041/1000 := by
  have x := d10
  have a := b.a14
  have z := b.b14
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (11/16))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact ⟨le_trans (by norm_num) h.lower, h.upper.trans (by norm_num)⟩
set_option maxHeartbeats 2000000 in
lemma check15 (b : SeriesBounds) : 40894/1000 ≤ denominator (23/32) ∧ denominator (23/32) ≤ 40895/1000 := by
  have x := d13
  have a := b.a15
  have z := b.b15
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (23/32))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact ⟨le_trans (by norm_num) h.lower, h.upper.trans (by norm_num)⟩
set_option maxHeartbeats 2000000 in
lemma check16 (b : SeriesBounds) : 40174/1000 ≤ denominator (3/4) ∧ denominator (3/4) ≤ 40175/1000 := by
  have x := d8
  have a := b.a16
  have z := b.b16
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (3/4))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact ⟨le_trans (by norm_num) h.lower, h.upper.trans (by norm_num)⟩
set_option maxHeartbeats 2000000 in
lemma check17 (b : SeriesBounds) : 40743/1000 ≤ denominator (25/32) ∧ denominator (25/32) ≤ 40744/1000 := by
  have x := d14
  have a := b.a17
  have z := b.b17
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (25/32))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact ⟨le_trans (by norm_num) h.lower, h.upper.trans (by norm_num)⟩
set_option maxHeartbeats 2000000 in
lemma check18 (b : SeriesBounds) : denominator (27737560827/34359738368) ≤ 422808762342/10000000000 := by
  have x := d45
  have a := b.a18
  have z := b.b18
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (27737560827/34359738368))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact h.upper.trans (by norm_num)
set_option maxHeartbeats 2000000 in
lemma check19 (b : SeriesBounds) : 422808762389/10000000000 ≤ denominator (27737560833/34359738368) := by
  have x := d77
  have a := b.a19
  have z := b.b19
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (27737560833/34359738368))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact le_trans (by norm_num) h.lower
set_option maxHeartbeats 2000000 in
lemma check20 (b : SeriesBounds) : 42724/1000 ≤ denominator (13/16) ∧ denominator (13/16) ≤ 42725/1000 := by
  have x := d78
  have a := b.a20
  have z := b.b20
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (13/16))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact ⟨le_trans (by norm_num) h.lower, h.upper.trans (by norm_num)⟩
set_option maxHeartbeats 2000000 in
lemma check21 (b : SeriesBounds) : 46562/1000 ≤ denominator (27/32) ∧ denominator (27/32) ≤ 46563/1000 := by
  have x := d15
  have a := b.a21
  have z := b.b21
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (27/32))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact ⟨le_trans (by norm_num) h.lower, h.upper.trans (by norm_num)⟩
set_option maxHeartbeats 2000000 in
lemma check22 (b : SeriesBounds) : 53316/1000 ≤ denominator (7/8) := by
  have x := d11
  have a := b.a22
  have z := b.b22
  have i := point 1
  have w := (i.div x (by norm_num) (by norm_num)).add x
  have m := ((point 2).mul a (by norm_num) (by norm_num)).div z (by norm_num) (by norm_num)
  have h := (m.mul w (by norm_num) (by norm_num)).div (i.sub (point (7/8))) (by norm_num) (by norm_num)
  simp only [yEq]
  exact le_trans (by norm_num) h.lower
set_option maxHeartbeats 4000000 in
theorem table (b : SeriesBounds) : Enclosures numerator denominator where
  e210 := (check1 b).1
  e211 := by simpa only [show (20/32:ℝ) = (5/8) by norm_num] using (check12 b)
  e212 := (check13 b).1
  e213 := by simpa only [show (22/32:ℝ) = (11/16) by norm_num] using (check0 b)
  e220 := by simpa only [show (24/32:ℝ) = (3/4) by norm_num] using (check2 b).1
  e221 := (check13 b).2
  e222 := by simpa only [show (22/32:ℝ) = (11/16) by norm_num] using (check14 b).1
  e223 := (check1 b).2
  e230 := (check3 b).1
  e231 := by simpa only [show (22/32:ℝ) = (11/16) by norm_num] using (check14 b).2
  e232 := (check15 b).1
  e233 := by simpa only [show (24/32:ℝ) = (3/4) by norm_num] using (check2 b).2
  e240 := by simpa only [show (26/32:ℝ) = (13/16) by norm_num] using (check6 b).1
  e241 := (check15 b).2
  e242 := by simpa only [show (24/32:ℝ) = (3/4) by norm_num] using (check16 b).1
  e243 := (check3 b).2
  e250 := (check7 b).1
  e251 := by simpa only [show (24/32:ℝ) = (3/4) by norm_num] using (check16 b).2
  e252 := (check17 b).1
  e253 := by simpa only [show (26/32:ℝ) = (13/16) by norm_num] using (check6 b).2
  e260 := by simpa only [show (28/32:ℝ) = (7/8) by norm_num] using (check8 b).1
  e261 := (check17 b).2
  e262 := by simpa only [show (26/32:ℝ) = (13/16) by norm_num] using (check20 b).1
  e263 := (check7 b).2
  e270 := (check9 b).1
  e271 := by simpa only [show (26/32:ℝ) = (13/16) by norm_num] using (check20 b).2
  e272 := (check21 b).1
  e273 := by simpa only [show (28/32:ℝ) = (7/8) by norm_num] using (check8 b).2
  e280 := by simpa only [show (30/32:ℝ) = (15/16) by norm_num] using (check10 b)
  e281 := (check21 b).2
  e282 := by simpa only [show (28/32:ℝ) = (7/8) by norm_num] using (check22 b)
  e283 := (check9 b).2
  loU := (check18 b)
  loL := (check4 b)
  hiU := (check5 b)
  hiL := (check19 b)
theorem checked_root (b : SeriesBounds) :
    ∃ s ∈ Ioo lo hi, numerator s / denominator s = 1 ∧
      ∀ t ∈ strip, numerator t / denominator t = 1 → t = s :=
  series_root (table b) (check11 b)
#print axioms checked_root
end Atlas
