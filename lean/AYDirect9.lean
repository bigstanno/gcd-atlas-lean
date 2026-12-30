import AYScore
noncomputable section
namespace Direct9
open Seven Pairing.Work.Growth Finset Real
open Pairing.Board (nScore)
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
def rows : List Row := [
  (36,24,0),
  (54,0,6),
  (72,0,2),
  (81,26,0),
  (90,0,1),
  (108,0,13),
  (126,0,1),
  (135,0,1),
  (144,0,1),
  (162,0,7),
  (180,0,1),
  (189,0,1),
  (216,0,15),
  (252,0,1),
  (270,0,8),
  (324,96,0),
  (360,0,1),
  (378,0,8),
  (405,0,3),
  (432,0,15),
  (486,0,2),
  (504,0,1),
  (540,0,12),
  (567,0,3),
  (630,0,1),
  (648,0,21),
  (675,0,1),
  (720,0,1),
  (756,0,12),
  (810,0,13),
  (864,0,10),
  (945,0,3),
  (972,0,5),
  (1008,0,1),
  (1080,0,10),
  (1134,0,13),
  (1215,0,2),
  (1296,87,0),
  (1323,0,1),
  (1350,0,2),
  (1512,0,10),
  (1620,0,17),
  (1701,0,2),
  (1728,0,4),
  (1890,0,6),
  (1944,0,9),
  (2025,54,0),
  (2160,0,8),
  (2268,0,17),
  (2430,0,6),
  (2592,0,18),
  (2646,0,2),
  (2700,0,2),
  (2835,0,4),
  (3024,0,8),
  (3240,0,18),
  (3402,0,6),
  (3456,0,1),
  (3780,0,6),
  (3888,0,11),
  (3969,54,0),
  (4050,0,4),
  (4320,0,5),
  (4536,0,18),
  (4725,0,1),
  (4860,0,9),
  (5184,128,0),
  (5292,0,2),
  (5400,0,2),
  (5670,0,13),
  (6048,0,5),
  (6075,0,1),
  (6480,0,16),
  (6615,0,1),
  (6804,0,9),
  (7560,0,6),
  (7776,0,10),
  (7938,0,4),
  (8100,52,0),
  (8505,0,4),
  (8640,0,3),
  (9072,0,16),
  (9450,0,1),
  (9720,0,11),
  (10368,0,4),
  (10584,0,2),
  (10800,0,1),
  (11340,0,11),
  (11907,0,1),
  (12096,0,3),
  (12150,0,2),
  (12960,0,9),
  (13230,0,1),
  (13608,0,11),
  (14175,0,2),
  (15120,0,3),
  (15552,0,7),
  (15876,52,0),
  (16200,0,4),
  (17010,0,7),
  (17280,0,1),
  (18144,0,9),
  (19440,0,9),
  (19845,0,2),
  (20736,0,1),
  (21168,0,1),
  (22680,0,11),
  (23814,0,2),
  (24192,0,1),
  (24300,0,2),
  (25920,0,5),
  (27216,0,9),
  (28350,0,2),
  (31104,0,3),
  (31752,0,4),
  (32400,25,0),
  (34020,0,6),
  (36288,0,5),
  (38880,0,5),
  (39690,0,2),
  (42525,0,1),
  (45360,0,7),
  (47628,0,2),
  (48600,0,2),
  (51840,0,2),
  (54432,0,5),
  (56700,0,2),
  (59535,0,1),
  (62208,0,1),
  (63504,25,0),
  (64800,0,2),
  (68040,0,5),
  (72576,0,2),
  (77760,0,2),
  (79380,0,2),
  (85050,0,1),
  (90720,0,5),
  (95256,0,2),
  (97200,0,1),
  (99225,27,0),
  (103680,0,1),
  (108864,0,2),
  (113400,0,2),
  (119070,0,1),
  (127008,0,2),
  (129600,27,0),
  (136080,0,2),
  (145152,0,1),
  (158760,0,2),
  (181440,0,2),
  (190512,0,1),
  (254016,27,0)
]
theorem test : accepts rows = true := by decide +kernel
#print axioms test
private theorem decomp4 (a : ℝ) : atom a 4 = atom a 2 * (atom a 2) := by
  rw [show (4:ℕ) = 2*2 by decide, atomMul]
private theorem decomp6 (a : ℝ) : atom a 6 = atom a 2 * (atom a 3) := by
  rw [show (6:ℕ) = 2*3 by decide, atomMul]
private theorem decomp8 (a : ℝ) : atom a 8 = atom a 2 * (atom a 2 * (atom a 2)) := by
  rw [show (8:ℕ) = 2*4 by decide, atomMul,decomp4]
private theorem decomp9 (a : ℝ) : atom a 9 = atom a 3 * (atom a 3) := by
  rw [show (9:ℕ) = 3*3 by decide, atomMul]
private theorem decomp10 (a : ℝ) : atom a 10 = atom a 2 * (atom a 5) := by
  rw [show (10:ℕ) = 2*5 by decide, atomMul]
private theorem decomp12 (a : ℝ) : atom a 12 = atom a 2 * (atom a 2 * (atom a 3)) := by
  rw [show (12:ℕ) = 2*6 by decide, atomMul,decomp6]
private theorem decomp14 (a : ℝ) : atom a 14 = atom a 2 * (atom a 7) := by
  rw [show (14:ℕ) = 2*7 by decide, atomMul]
private theorem decomp15 (a : ℝ) : atom a 15 = atom a 3 * (atom a 5) := by
  rw [show (15:ℕ) = 3*5 by decide, atomMul]
private theorem decomp18 (a : ℝ) : atom a 18 = atom a 2 * (atom a 3 * (atom a 3)) := by
  rw [show (18:ℕ) = 2*9 by decide, atomMul,decomp9]
private theorem decomp20 (a : ℝ) : atom a 20 = atom a 2 * (atom a 2 * (atom a 5)) := by
  rw [show (20:ℕ) = 2*10 by decide, atomMul,decomp10]
private theorem decomp21 (a : ℝ) : atom a 21 = atom a 3 * (atom a 7) := by
  rw [show (21:ℕ) = 3*7 by decide, atomMul]
private theorem decomp24 (a : ℝ) : atom a 24 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3))) := by
  rw [show (24:ℕ) = 2*12 by decide, atomMul,decomp12]
private theorem decomp28 (a : ℝ) : atom a 28 = atom a 2 * (atom a 2 * (atom a 7)) := by
  rw [show (28:ℕ) = 2*14 by decide, atomMul,decomp14]
private theorem decomp30 (a : ℝ) : atom a 30 = atom a 2 * (atom a 3 * (atom a 5)) := by
  rw [show (30:ℕ) = 2*15 by decide, atomMul,decomp15]
private theorem decomp35 (a : ℝ) : atom a 35 = atom a 5 * (atom a 7) := by
  rw [show (35:ℕ) = 5*7 by decide, atomMul]
private theorem decomp36 (a : ℝ) : atom a 36 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))) := by
  rw [show (36:ℕ) = 2*18 by decide, atomMul,decomp18]
private theorem decomp40 (a : ℝ) : atom a 40 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5))) := by
  rw [show (40:ℕ) = 2*20 by decide, atomMul,decomp20]
private theorem decomp42 (a : ℝ) : atom a 42 = atom a 2 * (atom a 3 * (atom a 7)) := by
  rw [show (42:ℕ) = 2*21 by decide, atomMul,decomp21]
private theorem decomp45 (a : ℝ) : atom a 45 = atom a 3 * (atom a 3 * (atom a 5)) := by
  rw [show (45:ℕ) = 3*15 by decide, atomMul,decomp15]
private theorem decomp27 (a : ℝ) : atom a 27 = atom a 3 * (atom a 3 * (atom a 3)) := by
  rw [show (27:ℕ) = 3*9 by decide, atomMul,decomp9]
private theorem decomp54 (a : ℝ) : atom a 54 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))) := by
  rw [show (54:ℕ) = 2*27 by decide, atomMul,decomp27]
private theorem decomp56 (a : ℝ) : atom a 56 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7))) := by
  rw [show (56:ℕ) = 2*28 by decide, atomMul,decomp28]
private theorem decomp63 (a : ℝ) : atom a 63 = atom a 3 * (atom a 3 * (atom a 7)) := by
  rw [show (63:ℕ) = 3*21 by decide, atomMul,decomp21]
private theorem decomp72 (a : ℝ) : atom a 72 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3)))) := by
  rw [show (72:ℕ) = 2*36 by decide, atomMul,decomp36]
private theorem decomp81 (a : ℝ) : atom a 81 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))) := by
  rw [show (81:ℕ) = 3*27 by decide, atomMul,decomp27]
private theorem decomp90 (a : ℝ) : atom a 90 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))) := by
  rw [show (90:ℕ) = 2*45 by decide, atomMul,decomp45]
private theorem decomp108 (a : ℝ) : atom a 108 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3)))) := by
  rw [show (108:ℕ) = 2*54 by decide, atomMul,decomp54]
private theorem decomp126 (a : ℝ) : atom a 126 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 7))) := by
  rw [show (126:ℕ) = 2*63 by decide, atomMul,decomp63]
private theorem decomp135 (a : ℝ) : atom a 135 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))) := by
  rw [show (135:ℕ) = 3*45 by decide, atomMul,decomp45]
private theorem decomp144 (a : ℝ) : atom a 144 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))))) := by
  rw [show (144:ℕ) = 2*72 by decide, atomMul,decomp72]
private theorem decomp162 (a : ℝ) : atom a 162 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))) := by
  rw [show (162:ℕ) = 2*81 by decide, atomMul,decomp81]
private theorem decomp180 (a : ℝ) : atom a 180 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5)))) := by
  rw [show (180:ℕ) = 2*90 by decide, atomMul,decomp90]
private theorem decomp189 (a : ℝ) : atom a 189 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))) := by
  rw [show (189:ℕ) = 3*63 by decide, atomMul,decomp63]
private theorem decomp216 (a : ℝ) : atom a 216 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))))) := by
  rw [show (216:ℕ) = 2*108 by decide, atomMul,decomp108]
private theorem decomp252 (a : ℝ) : atom a 252 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7)))) := by
  rw [show (252:ℕ) = 2*126 by decide, atomMul,decomp126]
private theorem decomp270 (a : ℝ) : atom a 270 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))) := by
  rw [show (270:ℕ) = 2*135 by decide, atomMul,decomp135]
private theorem decomp324 (a : ℝ) : atom a 324 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))))) := by
  rw [show (324:ℕ) = 2*162 by decide, atomMul,decomp162]
private theorem decomp360 (a : ℝ) : atom a 360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))))) := by
  rw [show (360:ℕ) = 2*180 by decide, atomMul,decomp180]
private theorem decomp378 (a : ℝ) : atom a 378 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))) := by
  rw [show (378:ℕ) = 2*189 by decide, atomMul,decomp189]
private theorem decomp405 (a : ℝ) : atom a 405 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))) := by
  rw [show (405:ℕ) = 3*135 by decide, atomMul,decomp135]
private theorem decomp432 (a : ℝ) : atom a 432 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3)))))) := by
  rw [show (432:ℕ) = 2*216 by decide, atomMul,decomp216]
private theorem decomp243 (a : ℝ) : atom a 243 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))) := by
  rw [show (243:ℕ) = 3*81 by decide, atomMul,decomp81]
private theorem decomp486 (a : ℝ) : atom a 486 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))))) := by
  rw [show (486:ℕ) = 2*243 by decide, atomMul,decomp243]
private theorem decomp504 (a : ℝ) : atom a 504 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7))))) := by
  rw [show (504:ℕ) = 2*252 by decide, atomMul,decomp252]
private theorem decomp540 (a : ℝ) : atom a 540 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))) := by
  rw [show (540:ℕ) = 2*270 by decide, atomMul,decomp270]
private theorem decomp567 (a : ℝ) : atom a 567 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))) := by
  rw [show (567:ℕ) = 3*189 by decide, atomMul,decomp189]
private theorem decomp105 (a : ℝ) : atom a 105 = atom a 3 * (atom a 5 * (atom a 7)) := by
  rw [show (105:ℕ) = 3*35 by decide, atomMul,decomp35]
private theorem decomp315 (a : ℝ) : atom a 315 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))) := by
  rw [show (315:ℕ) = 3*105 by decide, atomMul,decomp105]
private theorem decomp630 (a : ℝ) : atom a 630 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))) := by
  rw [show (630:ℕ) = 2*315 by decide, atomMul,decomp315]
private theorem decomp648 (a : ℝ) : atom a 648 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))))) := by
  rw [show (648:ℕ) = 2*324 by decide, atomMul,decomp324]
private theorem decomp25 (a : ℝ) : atom a 25 = atom a 5 * (atom a 5) := by
  rw [show (25:ℕ) = 5*5 by decide, atomMul]
private theorem decomp75 (a : ℝ) : atom a 75 = atom a 3 * (atom a 5 * (atom a 5)) := by
  rw [show (75:ℕ) = 3*25 by decide, atomMul,decomp25]
private theorem decomp225 (a : ℝ) : atom a 225 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))) := by
  rw [show (225:ℕ) = 3*75 by decide, atomMul,decomp75]
private theorem decomp675 (a : ℝ) : atom a 675 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))) := by
  rw [show (675:ℕ) = 3*225 by decide, atomMul,decomp225]
private theorem decomp720 (a : ℝ) : atom a 720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5)))))) := by
  rw [show (720:ℕ) = 2*360 by decide, atomMul,decomp360]
private theorem decomp756 (a : ℝ) : atom a 756 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))) := by
  rw [show (756:ℕ) = 2*378 by decide, atomMul,decomp378]
private theorem decomp810 (a : ℝ) : atom a 810 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))) := by
  rw [show (810:ℕ) = 2*405 by decide, atomMul,decomp405]
private theorem decomp864 (a : ℝ) : atom a 864 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))))))) := by
  rw [show (864:ℕ) = 2*432 by decide, atomMul,decomp432]
private theorem decomp945 (a : ℝ) : atom a 945 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))) := by
  rw [show (945:ℕ) = 3*315 by decide, atomMul,decomp315]
private theorem decomp972 (a : ℝ) : atom a 972 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))))) := by
  rw [show (972:ℕ) = 2*486 by decide, atomMul,decomp486]
private theorem decomp1008 (a : ℝ) : atom a 1008 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7)))))) := by
  rw [show (1008:ℕ) = 2*504 by decide, atomMul,decomp504]
private theorem decomp1080 (a : ℝ) : atom a 1080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))) := by
  rw [show (1080:ℕ) = 2*540 by decide, atomMul,decomp540]
private theorem decomp1134 (a : ℝ) : atom a 1134 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))) := by
  rw [show (1134:ℕ) = 2*567 by decide, atomMul,decomp567]
private theorem decomp1215 (a : ℝ) : atom a 1215 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))) := by
  rw [show (1215:ℕ) = 3*405 by decide, atomMul,decomp405]
private theorem decomp1296 (a : ℝ) : atom a 1296 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))))))) := by
  rw [show (1296:ℕ) = 2*648 by decide, atomMul,decomp648]
private theorem decomp49 (a : ℝ) : atom a 49 = atom a 7 * (atom a 7) := by
  rw [show (49:ℕ) = 7*7 by decide, atomMul]
private theorem decomp147 (a : ℝ) : atom a 147 = atom a 3 * (atom a 7 * (atom a 7)) := by
  rw [show (147:ℕ) = 3*49 by decide, atomMul,decomp49]
private theorem decomp441 (a : ℝ) : atom a 441 = atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))) := by
  rw [show (441:ℕ) = 3*147 by decide, atomMul,decomp147]
private theorem decomp1323 (a : ℝ) : atom a 1323 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))) := by
  rw [show (1323:ℕ) = 3*441 by decide, atomMul,decomp441]
private theorem decomp1350 (a : ℝ) : atom a 1350 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))) := by
  rw [show (1350:ℕ) = 2*675 by decide, atomMul,decomp675]
private theorem decomp1512 (a : ℝ) : atom a 1512 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))) := by
  rw [show (1512:ℕ) = 2*756 by decide, atomMul,decomp756]
private theorem decomp1620 (a : ℝ) : atom a 1620 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))) := by
  rw [show (1620:ℕ) = 2*810 by decide, atomMul,decomp810]
private theorem decomp1701 (a : ℝ) : atom a 1701 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))) := by
  rw [show (1701:ℕ) = 3*567 by decide, atomMul,decomp567]
private theorem decomp1728 (a : ℝ) : atom a 1728 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3)))))))) := by
  rw [show (1728:ℕ) = 2*864 by decide, atomMul,decomp864]
private theorem decomp1890 (a : ℝ) : atom a 1890 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))) := by
  rw [show (1890:ℕ) = 2*945 by decide, atomMul,decomp945]
private theorem decomp1944 (a : ℝ) : atom a 1944 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))))))) := by
  rw [show (1944:ℕ) = 2*972 by decide, atomMul,decomp972]
private theorem decomp2025 (a : ℝ) : atom a 2025 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))) := by
  rw [show (2025:ℕ) = 3*675 by decide, atomMul,decomp675]
private theorem decomp2160 (a : ℝ) : atom a 2160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))) := by
  rw [show (2160:ℕ) = 2*1080 by decide, atomMul,decomp1080]
private theorem decomp2268 (a : ℝ) : atom a 2268 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))) := by
  rw [show (2268:ℕ) = 2*1134 by decide, atomMul,decomp1134]
private theorem decomp2430 (a : ℝ) : atom a 2430 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))) := by
  rw [show (2430:ℕ) = 2*1215 by decide, atomMul,decomp1215]
private theorem decomp2592 (a : ℝ) : atom a 2592 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))))))) := by
  rw [show (2592:ℕ) = 2*1296 by decide, atomMul,decomp1296]
private theorem decomp2646 (a : ℝ) : atom a 2646 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))) := by
  rw [show (2646:ℕ) = 2*1323 by decide, atomMul,decomp1323]
private theorem decomp2700 (a : ℝ) : atom a 2700 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))) := by
  rw [show (2700:ℕ) = 2*1350 by decide, atomMul,decomp1350]
private theorem decomp2835 (a : ℝ) : atom a 2835 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))) := by
  rw [show (2835:ℕ) = 3*945 by decide, atomMul,decomp945]
private theorem decomp3024 (a : ℝ) : atom a 3024 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))) := by
  rw [show (3024:ℕ) = 2*1512 by decide, atomMul,decomp1512]
private theorem decomp3240 (a : ℝ) : atom a 3240 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))) := by
  rw [show (3240:ℕ) = 2*1620 by decide, atomMul,decomp1620]
private theorem decomp3402 (a : ℝ) : atom a 3402 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))) := by
  rw [show (3402:ℕ) = 2*1701 by decide, atomMul,decomp1701]
private theorem decomp3456 (a : ℝ) : atom a 3456 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))))))))) := by
  rw [show (3456:ℕ) = 2*1728 by decide, atomMul,decomp1728]
private theorem decomp3780 (a : ℝ) : atom a 3780 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))) := by
  rw [show (3780:ℕ) = 2*1890 by decide, atomMul,decomp1890]
private theorem decomp3888 (a : ℝ) : atom a 3888 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))))))) := by
  rw [show (3888:ℕ) = 2*1944 by decide, atomMul,decomp1944]
private theorem decomp3969 (a : ℝ) : atom a 3969 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))) := by
  rw [show (3969:ℕ) = 3*1323 by decide, atomMul,decomp1323]
private theorem decomp4050 (a : ℝ) : atom a 4050 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))) := by
  rw [show (4050:ℕ) = 2*2025 by decide, atomMul,decomp2025]
private theorem decomp4320 (a : ℝ) : atom a 4320 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))))) := by
  rw [show (4320:ℕ) = 2*2160 by decide, atomMul,decomp2160]
private theorem decomp4536 (a : ℝ) : atom a 4536 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))) := by
  rw [show (4536:ℕ) = 2*2268 by decide, atomMul,decomp2268]
private theorem decomp175 (a : ℝ) : atom a 175 = atom a 5 * (atom a 5 * (atom a 7)) := by
  rw [show (175:ℕ) = 5*35 by decide, atomMul,decomp35]
private theorem decomp525 (a : ℝ) : atom a 525 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 7))) := by
  rw [show (525:ℕ) = 3*175 by decide, atomMul,decomp175]
private theorem decomp1575 (a : ℝ) : atom a 1575 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7)))) := by
  rw [show (1575:ℕ) = 3*525 by decide, atomMul,decomp525]
private theorem decomp4725 (a : ℝ) : atom a 4725 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7))))) := by
  rw [show (4725:ℕ) = 3*1575 by decide, atomMul,decomp1575]
private theorem decomp4860 (a : ℝ) : atom a 4860 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))) := by
  rw [show (4860:ℕ) = 2*2430 by decide, atomMul,decomp2430]
private theorem decomp5184 (a : ℝ) : atom a 5184 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))))))))) := by
  rw [show (5184:ℕ) = 2*2592 by decide, atomMul,decomp2592]
private theorem decomp5292 (a : ℝ) : atom a 5292 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))) := by
  rw [show (5292:ℕ) = 2*2646 by decide, atomMul,decomp2646]
private theorem decomp5400 (a : ℝ) : atom a 5400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))))) := by
  rw [show (5400:ℕ) = 2*2700 by decide, atomMul,decomp2700]
private theorem decomp5670 (a : ℝ) : atom a 5670 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))) := by
  rw [show (5670:ℕ) = 2*2835 by decide, atomMul,decomp2835]
private theorem decomp6048 (a : ℝ) : atom a 6048 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))))) := by
  rw [show (6048:ℕ) = 2*3024 by decide, atomMul,decomp3024]
private theorem decomp6075 (a : ℝ) : atom a 6075 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))) := by
  rw [show (6075:ℕ) = 3*2025 by decide, atomMul,decomp2025]
private theorem decomp6480 (a : ℝ) : atom a 6480 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))))) := by
  rw [show (6480:ℕ) = 2*3240 by decide, atomMul,decomp3240]
private theorem decomp245 (a : ℝ) : atom a 245 = atom a 5 * (atom a 7 * (atom a 7)) := by
  rw [show (245:ℕ) = 5*49 by decide, atomMul,decomp49]
private theorem decomp735 (a : ℝ) : atom a 735 = atom a 3 * (atom a 5 * (atom a 7 * (atom a 7))) := by
  rw [show (735:ℕ) = 3*245 by decide, atomMul,decomp245]
private theorem decomp2205 (a : ℝ) : atom a 2205 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7)))) := by
  rw [show (2205:ℕ) = 3*735 by decide, atomMul,decomp735]
private theorem decomp6615 (a : ℝ) : atom a 6615 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7))))) := by
  rw [show (6615:ℕ) = 3*2205 by decide, atomMul,decomp2205]
private theorem decomp6804 (a : ℝ) : atom a 6804 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))) := by
  rw [show (6804:ℕ) = 2*3402 by decide, atomMul,decomp3402]
private theorem decomp7560 (a : ℝ) : atom a 7560 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))))) := by
  rw [show (7560:ℕ) = 2*3780 by decide, atomMul,decomp3780]
private theorem decomp7776 (a : ℝ) : atom a 7776 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))))))))) := by
  rw [show (7776:ℕ) = 2*3888 by decide, atomMul,decomp3888]
private theorem decomp7938 (a : ℝ) : atom a 7938 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))) := by
  rw [show (7938:ℕ) = 2*3969 by decide, atomMul,decomp3969]
private theorem decomp8100 (a : ℝ) : atom a 8100 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))))) := by
  rw [show (8100:ℕ) = 2*4050 by decide, atomMul,decomp4050]
private theorem decomp8505 (a : ℝ) : atom a 8505 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))) := by
  rw [show (8505:ℕ) = 3*2835 by decide, atomMul,decomp2835]
private theorem decomp8640 (a : ℝ) : atom a 8640 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))))) := by
  rw [show (8640:ℕ) = 2*4320 by decide, atomMul,decomp4320]
private theorem decomp9072 (a : ℝ) : atom a 9072 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))))) := by
  rw [show (9072:ℕ) = 2*4536 by decide, atomMul,decomp4536]
private theorem decomp9450 (a : ℝ) : atom a 9450 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7)))))) := by
  rw [show (9450:ℕ) = 2*4725 by decide, atomMul,decomp4725]
private theorem decomp9720 (a : ℝ) : atom a 9720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))))) := by
  rw [show (9720:ℕ) = 2*4860 by decide, atomMul,decomp4860]
private theorem decomp10368 (a : ℝ) : atom a 10368 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))))))))) := by
  rw [show (10368:ℕ) = 2*5184 by decide, atomMul,decomp5184]
private theorem decomp10584 (a : ℝ) : atom a 10584 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))))) := by
  rw [show (10584:ℕ) = 2*5292 by decide, atomMul,decomp5292]
private theorem decomp10800 (a : ℝ) : atom a 10800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))))) := by
  rw [show (10800:ℕ) = 2*5400 by decide, atomMul,decomp5400]
private theorem decomp11340 (a : ℝ) : atom a 11340 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))))) := by
  rw [show (11340:ℕ) = 2*5670 by decide, atomMul,decomp5670]
private theorem decomp11907 (a : ℝ) : atom a 11907 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))) := by
  rw [show (11907:ℕ) = 3*3969 by decide, atomMul,decomp3969]
private theorem decomp12096 (a : ℝ) : atom a 12096 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))))) := by
  rw [show (12096:ℕ) = 2*6048 by decide, atomMul,decomp6048]
private theorem decomp12150 (a : ℝ) : atom a 12150 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))))) := by
  rw [show (12150:ℕ) = 2*6075 by decide, atomMul,decomp6075]
private theorem decomp12960 (a : ℝ) : atom a 12960 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))))) := by
  rw [show (12960:ℕ) = 2*6480 by decide, atomMul,decomp6480]
private theorem decomp13230 (a : ℝ) : atom a 13230 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7)))))) := by
  rw [show (13230:ℕ) = 2*6615 by decide, atomMul,decomp6615]
private theorem decomp13608 (a : ℝ) : atom a 13608 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))))) := by
  rw [show (13608:ℕ) = 2*6804 by decide, atomMul,decomp6804]
private theorem decomp14175 (a : ℝ) : atom a 14175 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7)))))) := by
  rw [show (14175:ℕ) = 3*4725 by decide, atomMul,decomp4725]
private theorem decomp15120 (a : ℝ) : atom a 15120 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (15120:ℕ) = 2*7560 by decide, atomMul,decomp7560]
private theorem decomp15552 (a : ℝ) : atom a 15552 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))))))))) := by
  rw [show (15552:ℕ) = 2*7776 by decide, atomMul,decomp7776]
private theorem decomp15876 (a : ℝ) : atom a 15876 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))))) := by
  rw [show (15876:ℕ) = 2*7938 by decide, atomMul,decomp7938]
private theorem decomp16200 (a : ℝ) : atom a 16200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))))) := by
  rw [show (16200:ℕ) = 2*8100 by decide, atomMul,decomp8100]
private theorem decomp17010 (a : ℝ) : atom a 17010 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))))) := by
  rw [show (17010:ℕ) = 2*8505 by decide, atomMul,decomp8505]
private theorem decomp17280 (a : ℝ) : atom a 17280 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))))))) := by
  rw [show (17280:ℕ) = 2*8640 by decide, atomMul,decomp8640]
private theorem decomp18144 (a : ℝ) : atom a 18144 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))))) := by
  rw [show (18144:ℕ) = 2*9072 by decide, atomMul,decomp9072]
private theorem decomp19440 (a : ℝ) : atom a 19440 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))))) := by
  rw [show (19440:ℕ) = 2*9720 by decide, atomMul,decomp9720]
private theorem decomp19845 (a : ℝ) : atom a 19845 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7)))))) := by
  rw [show (19845:ℕ) = 3*6615 by decide, atomMul,decomp6615]
private theorem decomp20736 (a : ℝ) : atom a 20736 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))))))))))) := by
  rw [show (20736:ℕ) = 2*10368 by decide, atomMul,decomp10368]
private theorem decomp21168 (a : ℝ) : atom a 21168 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (21168:ℕ) = 2*10584 by decide, atomMul,decomp10584]
private theorem decomp22680 (a : ℝ) : atom a 22680 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (22680:ℕ) = 2*11340 by decide, atomMul,decomp11340]
private theorem decomp23814 (a : ℝ) : atom a 23814 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))))) := by
  rw [show (23814:ℕ) = 2*11907 by decide, atomMul,decomp11907]
private theorem decomp24192 (a : ℝ) : atom a 24192 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))))))) := by
  rw [show (24192:ℕ) = 2*12096 by decide, atomMul,decomp12096]
private theorem decomp24300 (a : ℝ) : atom a 24300 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))))) := by
  rw [show (24300:ℕ) = 2*12150 by decide, atomMul,decomp12150]
private theorem decomp25920 (a : ℝ) : atom a 25920 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))))))) := by
  rw [show (25920:ℕ) = 2*12960 by decide, atomMul,decomp12960]
private theorem decomp27216 (a : ℝ) : atom a 27216 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))))) := by
  rw [show (27216:ℕ) = 2*13608 by decide, atomMul,decomp13608]
private theorem decomp28350 (a : ℝ) : atom a 28350 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7))))))) := by
  rw [show (28350:ℕ) = 2*14175 by decide, atomMul,decomp14175]
private theorem decomp31104 (a : ℝ) : atom a 31104 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3))))))))))) := by
  rw [show (31104:ℕ) = 2*15552 by decide, atomMul,decomp15552]
private theorem decomp31752 (a : ℝ) : atom a 31752 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (31752:ℕ) = 2*15876 by decide, atomMul,decomp15876]
private theorem decomp32400 (a : ℝ) : atom a 32400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))))))) := by
  rw [show (32400:ℕ) = 2*16200 by decide, atomMul,decomp16200]
private theorem decomp34020 (a : ℝ) : atom a 34020 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (34020:ℕ) = 2*17010 by decide, atomMul,decomp17010]
private theorem decomp36288 (a : ℝ) : atom a 36288 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))))))) := by
  rw [show (36288:ℕ) = 2*18144 by decide, atomMul,decomp18144]
private theorem decomp38880 (a : ℝ) : atom a 38880 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))))))) := by
  rw [show (38880:ℕ) = 2*19440 by decide, atomMul,decomp19440]
private theorem decomp39690 (a : ℝ) : atom a 39690 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7))))))) := by
  rw [show (39690:ℕ) = 2*19845 by decide, atomMul,decomp19845]
private theorem decomp42525 (a : ℝ) : atom a 42525 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7))))))) := by
  rw [show (42525:ℕ) = 3*14175 by decide, atomMul,decomp14175]
private theorem decomp45360 (a : ℝ) : atom a 45360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))))))) := by
  rw [show (45360:ℕ) = 2*22680 by decide, atomMul,decomp22680]
private theorem decomp47628 (a : ℝ) : atom a 47628 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (47628:ℕ) = 2*23814 by decide, atomMul,decomp23814]
private theorem decomp48600 (a : ℝ) : atom a 48600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))))))) := by
  rw [show (48600:ℕ) = 2*24300 by decide, atomMul,decomp24300]
private theorem decomp51840 (a : ℝ) : atom a 51840 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))))))) := by
  rw [show (51840:ℕ) = 2*25920 by decide, atomMul,decomp25920]
private theorem decomp54432 (a : ℝ) : atom a 54432 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))))))) := by
  rw [show (54432:ℕ) = 2*27216 by decide, atomMul,decomp27216]
private theorem decomp56700 (a : ℝ) : atom a 56700 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (56700:ℕ) = 2*28350 by decide, atomMul,decomp28350]
private theorem decomp59535 (a : ℝ) : atom a 59535 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7))))))) := by
  rw [show (59535:ℕ) = 3*19845 by decide, atomMul,decomp19845]
private theorem decomp62208 (a : ℝ) : atom a 62208 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3)))))))))))) := by
  rw [show (62208:ℕ) = 2*31104 by decide, atomMul,decomp31104]
private theorem decomp63504 (a : ℝ) : atom a 63504 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))))))) := by
  rw [show (63504:ℕ) = 2*31752 by decide, atomMul,decomp31752]
private theorem decomp64800 (a : ℝ) : atom a 64800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))))))) := by
  rw [show (64800:ℕ) = 2*32400 by decide, atomMul,decomp32400]
private theorem decomp68040 (a : ℝ) : atom a 68040 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))))))) := by
  rw [show (68040:ℕ) = 2*34020 by decide, atomMul,decomp34020]
private theorem decomp72576 (a : ℝ) : atom a 72576 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))))))) := by
  rw [show (72576:ℕ) = 2*36288 by decide, atomMul,decomp36288]
private theorem decomp77760 (a : ℝ) : atom a 77760 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))))))) := by
  rw [show (77760:ℕ) = 2*38880 by decide, atomMul,decomp38880]
private theorem decomp79380 (a : ℝ) : atom a 79380 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (79380:ℕ) = 2*39690 by decide, atomMul,decomp39690]
private theorem decomp85050 (a : ℝ) : atom a 85050 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (85050:ℕ) = 2*42525 by decide, atomMul,decomp42525]
private theorem decomp90720 (a : ℝ) : atom a 90720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))))))) := by
  rw [show (90720:ℕ) = 2*45360 by decide, atomMul,decomp45360]
private theorem decomp95256 (a : ℝ) : atom a 95256 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))))))) := by
  rw [show (95256:ℕ) = 2*47628 by decide, atomMul,decomp47628]
private theorem decomp97200 (a : ℝ) : atom a 97200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))))))) := by
  rw [show (97200:ℕ) = 2*48600 by decide, atomMul,decomp48600]
private theorem decomp1225 (a : ℝ) : atom a 1225 = atom a 5 * (atom a 5 * (atom a 7 * (atom a 7))) := by
  rw [show (1225:ℕ) = 5*245 by decide, atomMul,decomp245]
private theorem decomp3675 (a : ℝ) : atom a 3675 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7)))) := by
  rw [show (3675:ℕ) = 3*1225 by decide, atomMul,decomp1225]
private theorem decomp11025 (a : ℝ) : atom a 11025 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7))))) := by
  rw [show (11025:ℕ) = 3*3675 by decide, atomMul,decomp3675]
private theorem decomp33075 (a : ℝ) : atom a 33075 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7)))))) := by
  rw [show (33075:ℕ) = 3*11025 by decide, atomMul,decomp11025]
private theorem decomp99225 (a : ℝ) : atom a 99225 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7))))))) := by
  rw [show (99225:ℕ) = 3*33075 by decide, atomMul,decomp33075]
private theorem decomp103680 (a : ℝ) : atom a 103680 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))))))))) := by
  rw [show (103680:ℕ) = 2*51840 by decide, atomMul,decomp51840]
private theorem decomp108864 (a : ℝ) : atom a 108864 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))))))) := by
  rw [show (108864:ℕ) = 2*54432 by decide, atomMul,decomp54432]
private theorem decomp113400 (a : ℝ) : atom a 113400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7))))))))) := by
  rw [show (113400:ℕ) = 2*56700 by decide, atomMul,decomp56700]
private theorem decomp119070 (a : ℝ) : atom a 119070 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (119070:ℕ) = 2*59535 by decide, atomMul,decomp59535]
private theorem decomp127008 (a : ℝ) : atom a 127008 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))))))) := by
  rw [show (127008:ℕ) = 2*63504 by decide, atomMul,decomp63504]
private theorem decomp129600 (a : ℝ) : atom a 129600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))))))))) := by
  rw [show (129600:ℕ) = 2*64800 by decide, atomMul,decomp64800]
private theorem decomp136080 (a : ℝ) : atom a 136080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))))))) := by
  rw [show (136080:ℕ) = 2*68040 by decide, atomMul,decomp68040]
private theorem decomp145152 (a : ℝ) : atom a 145152 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))))))))) := by
  rw [show (145152:ℕ) = 2*72576 by decide, atomMul,decomp72576]
private theorem decomp158760 (a : ℝ) : atom a 158760 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7))))))))) := by
  rw [show (158760:ℕ) = 2*79380 by decide, atomMul,decomp79380]
private theorem decomp181440 (a : ℝ) : atom a 181440 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))))))))) := by
  rw [show (181440:ℕ) = 2*90720 by decide, atomMul,decomp90720]
private theorem decomp190512 (a : ℝ) : atom a 190512 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))))))) := by
  rw [show (190512:ℕ) = 2*95256 by decide, atomMul,decomp95256]
private theorem decomp254016 (a : ℝ) : atom a 254016 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))))))))) := by
  rw [show (254016:ℕ) = 2*127008 by decide, atomMul,decomp127008]
theorem identity (a : ℝ) :
    56*obs 8 a - old 8 a*inc 8 a = 4*(total a rows) := by
  simp only [obs,old,inc,Study03.total,Study03.off,Fin.sum_univ_succ]
  norm_num [kernel,aaDen]
  simp only [rows,total,decomp4, decomp6, decomp8, decomp9, decomp10, decomp12, decomp14, decomp15, decomp18, decomp20, decomp21, decomp24, decomp28, decomp30, decomp35, decomp36, decomp40, decomp42, decomp45, decomp54, decomp56, decomp63, decomp72, decomp81, decomp90, decomp108, decomp126, decomp135, decomp144, decomp162, decomp180, decomp189, decomp216, decomp252, decomp270, decomp324, decomp360, decomp378, decomp405, decomp432, decomp486, decomp504, decomp540, decomp567, decomp630, decomp648, decomp675, decomp720, decomp756, decomp810, decomp864, decomp945, decomp972, decomp1008, decomp1080, decomp1134, decomp1215, decomp1296, decomp1323, decomp1350, decomp1512, decomp1620, decomp1701, decomp1728, decomp1890, decomp1944, decomp2025, decomp2160, decomp2268, decomp2430, decomp2592, decomp2646, decomp2700, decomp2835, decomp3024, decomp3240, decomp3402, decomp3456, decomp3780, decomp3888, decomp3969, decomp4050, decomp4320, decomp4536, decomp4725, decomp4860, decomp5184, decomp5292, decomp5400, decomp5670, decomp6048, decomp6075, decomp6480, decomp6615, decomp6804, decomp7560, decomp7776, decomp7938, decomp8100, decomp8505, decomp8640, decomp9072, decomp9450, decomp9720, decomp10368, decomp10584, decomp10800, decomp11340, decomp11907, decomp12096, decomp12150, decomp12960, decomp13230, decomp13608, decomp14175, decomp15120, decomp15552, decomp15876, decomp16200, decomp17010, decomp17280, decomp18144, decomp19440, decomp19845, decomp20736, decomp21168, decomp22680, decomp23814, decomp24192, decomp24300, decomp25920, decomp27216, decomp28350, decomp31104, decomp31752, decomp32400, decomp34020, decomp36288, decomp38880, decomp39690, decomp42525, decomp45360, decomp47628, decomp48600, decomp51840, decomp54432, decomp56700, decomp59535, decomp62208, decomp63504, decomp64800, decomp68040, decomp72576, decomp77760, decomp79380, decomp85050, decomp90720, decomp95256, decomp97200, decomp99225, decomp103680, decomp108864, decomp113400, decomp119070, decomp127008, decomp129600, decomp136080, decomp145152, decomp158760, decomp181440, decomp190512, decomp254016]
  push_cast
  ring
theorem score9 {a : ℝ} (ha : 0 < a) : 1 < nScore a 9 := by
  have ht := certified test ha
  rw [above (by decide : 4 ≤ 9) a]
  norm_num
  linarith only [identity a, ht]
#print axioms score9
end Direct9
