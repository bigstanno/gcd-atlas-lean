import AYScore
noncomputable section
namespace Direct8
open Seven Pairing.Work.Growth Finset Real
open Pairing.Board (nScore)
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
def rows : List Row := [
  (16,18,0),
  (24,0,2),
  (32,0,4),
  (40,0,1),
  (48,0,8),
  (56,0,1),
  (64,38,0),
  (72,0,2),
  (80,0,2),
  (96,0,13),
  (112,0,2),
  (120,0,2),
  (128,0,1),
  (144,35,0),
  (160,0,6),
  (168,0,2),
  (192,0,12),
  (224,0,6),
  (240,0,7),
  (280,0,1),
  (288,0,11),
  (320,0,6),
  (336,0,7),
  (360,0,1),
  (384,0,6),
  (400,0,1),
  (448,0,6),
  (480,0,12),
  (504,0,1),
  (560,0,3),
  (576,92,0),
  (640,0,5),
  (672,0,12),
  (720,0,3),
  (768,0,1),
  (784,0,1),
  (800,0,2),
  (840,0,1),
  (864,0,2),
  (896,0,5),
  (960,0,15),
  (1008,0,3),
  (1120,0,5),
  (1152,0,6),
  (1200,0,1),
  (1280,0,1),
  (1344,0,15),
  (1440,0,7),
  (1568,0,2),
  (1600,60,0),
  (1680,0,4),
  (1728,0,3),
  (1792,0,1),
  (1920,0,11),
  (2016,0,7),
  (2240,0,6),
  (2304,0,1),
  (2352,0,1),
  (2400,0,3),
  (2688,0,11),
  (2800,0,1),
  (2880,0,9),
  (3136,60,0),
  (3200,0,2),
  (3360,0,8),
  (3456,0,1),
  (3840,0,3),
  (3920,0,1),
  (4032,0,9),
  (4320,0,1),
  (4480,0,7),
  (4704,0,3),
  (4800,0,4),
  (5376,0,3),
  (5600,0,1),
  (5760,0,6),
  (6048,0,1),
  (6272,0,2),
  (6400,0,1),
  (6720,0,11),
  (7200,0,1),
  (7840,0,1),
  (8064,0,6),
  (8640,0,1),
  (8960,0,3),
  (9408,0,4),
  (9600,0,3),
  (10080,0,3),
  (11200,0,2),
  (11520,0,1),
  (11760,0,1),
  (12096,0,1),
  (12544,0,1),
  (13440,0,9),
  (14112,0,1),
  (14400,40,0),
  (15680,0,2),
  (16128,0,1),
  (16800,0,1),
  (18816,0,3),
  (19200,0,1),
  (20160,0,4),
  (22400,0,1),
  (23520,2,0),
  (26880,0,3),
  (28224,40,0),
  (28800,0,1),
  (31360,0,1),
  (33600,0,2),
  (37632,0,1),
  (40320,0,2),
  (44800,0,1),
  (47040,0,5),
  (56448,0,1),
  (62720,0,1),
  (67200,0,1),
  (78400,20,0)
]
theorem test : accepts rows = true := by decide +kernel
#print axioms test
private theorem decomp4 (a : ℝ) : atom a 4 = atom a 2 * (atom a 2) := by
  rw [show (4:ℕ) = 2*2 by decide, atomMul]
private theorem decomp6 (a : ℝ) : atom a 6 = atom a 2 * (atom a 3) := by
  rw [show (6:ℕ) = 2*3 by decide, atomMul]
private theorem decomp8 (a : ℝ) : atom a 8 = atom a 2 * (atom a 2 * (atom a 2)) := by
  rw [show (8:ℕ) = 2*4 by decide, atomMul,decomp4]
private theorem decomp10 (a : ℝ) : atom a 10 = atom a 2 * (atom a 5) := by
  rw [show (10:ℕ) = 2*5 by decide, atomMul]
private theorem decomp12 (a : ℝ) : atom a 12 = atom a 2 * (atom a 2 * (atom a 3)) := by
  rw [show (12:ℕ) = 2*6 by decide, atomMul,decomp6]
private theorem decomp14 (a : ℝ) : atom a 14 = atom a 2 * (atom a 7) := by
  rw [show (14:ℕ) = 2*7 by decide, atomMul]
private theorem decomp15 (a : ℝ) : atom a 15 = atom a 3 * (atom a 5) := by
  rw [show (15:ℕ) = 3*5 by decide, atomMul]
private theorem decomp16 (a : ℝ) : atom a 16 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2))) := by
  rw [show (16:ℕ) = 2*8 by decide, atomMul,decomp8]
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
private theorem decomp32 (a : ℝ) : atom a 32 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2)))) := by
  rw [show (32:ℕ) = 2*16 by decide, atomMul,decomp16]
private theorem decomp35 (a : ℝ) : atom a 35 = atom a 5 * (atom a 7) := by
  rw [show (35:ℕ) = 5*7 by decide, atomMul]
private theorem decomp40 (a : ℝ) : atom a 40 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5))) := by
  rw [show (40:ℕ) = 2*20 by decide, atomMul,decomp20]
private theorem decomp42 (a : ℝ) : atom a 42 = atom a 2 * (atom a 3 * (atom a 7)) := by
  rw [show (42:ℕ) = 2*21 by decide, atomMul,decomp21]
private theorem decomp48 (a : ℝ) : atom a 48 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3)))) := by
  rw [show (48:ℕ) = 2*24 by decide, atomMul,decomp24]
private theorem decomp56 (a : ℝ) : atom a 56 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7))) := by
  rw [show (56:ℕ) = 2*28 by decide, atomMul,decomp28]
private theorem decomp64 (a : ℝ) : atom a 64 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2))))) := by
  rw [show (64:ℕ) = 2*32 by decide, atomMul,decomp32]
private theorem decomp9 (a : ℝ) : atom a 9 = atom a 3 * (atom a 3) := by
  rw [show (9:ℕ) = 3*3 by decide, atomMul]
private theorem decomp18 (a : ℝ) : atom a 18 = atom a 2 * (atom a 3 * (atom a 3)) := by
  rw [show (18:ℕ) = 2*9 by decide, atomMul,decomp9]
private theorem decomp36 (a : ℝ) : atom a 36 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))) := by
  rw [show (36:ℕ) = 2*18 by decide, atomMul,decomp18]
private theorem decomp72 (a : ℝ) : atom a 72 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3)))) := by
  rw [show (72:ℕ) = 2*36 by decide, atomMul,decomp36]
private theorem decomp80 (a : ℝ) : atom a 80 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5)))) := by
  rw [show (80:ℕ) = 2*40 by decide, atomMul,decomp40]
private theorem decomp96 (a : ℝ) : atom a 96 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3))))) := by
  rw [show (96:ℕ) = 2*48 by decide, atomMul,decomp48]
private theorem decomp112 (a : ℝ) : atom a 112 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7)))) := by
  rw [show (112:ℕ) = 2*56 by decide, atomMul,decomp56]
private theorem decomp60 (a : ℝ) : atom a 60 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5))) := by
  rw [show (60:ℕ) = 2*30 by decide, atomMul,decomp30]
private theorem decomp120 (a : ℝ) : atom a 120 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5)))) := by
  rw [show (120:ℕ) = 2*60 by decide, atomMul,decomp60]
private theorem decomp128 (a : ℝ) : atom a 128 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2)))))) := by
  rw [show (128:ℕ) = 2*64 by decide, atomMul,decomp64]
private theorem decomp144 (a : ℝ) : atom a 144 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))))) := by
  rw [show (144:ℕ) = 2*72 by decide, atomMul,decomp72]
private theorem decomp160 (a : ℝ) : atom a 160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5))))) := by
  rw [show (160:ℕ) = 2*80 by decide, atomMul,decomp80]
private theorem decomp84 (a : ℝ) : atom a 84 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7))) := by
  rw [show (84:ℕ) = 2*42 by decide, atomMul,decomp42]
private theorem decomp168 (a : ℝ) : atom a 168 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7)))) := by
  rw [show (168:ℕ) = 2*84 by decide, atomMul,decomp84]
private theorem decomp192 (a : ℝ) : atom a 192 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3)))))) := by
  rw [show (192:ℕ) = 2*96 by decide, atomMul,decomp96]
private theorem decomp224 (a : ℝ) : atom a 224 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7))))) := by
  rw [show (224:ℕ) = 2*112 by decide, atomMul,decomp112]
private theorem decomp240 (a : ℝ) : atom a 240 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5))))) := by
  rw [show (240:ℕ) = 2*120 by decide, atomMul,decomp120]
private theorem decomp70 (a : ℝ) : atom a 70 = atom a 2 * (atom a 5 * (atom a 7)) := by
  rw [show (70:ℕ) = 2*35 by decide, atomMul,decomp35]
private theorem decomp140 (a : ℝ) : atom a 140 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 7))) := by
  rw [show (140:ℕ) = 2*70 by decide, atomMul,decomp70]
private theorem decomp280 (a : ℝ) : atom a 280 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7)))) := by
  rw [show (280:ℕ) = 2*140 by decide, atomMul,decomp140]
private theorem decomp288 (a : ℝ) : atom a 288 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3)))))) := by
  rw [show (288:ℕ) = 2*144 by decide, atomMul,decomp144]
private theorem decomp320 (a : ℝ) : atom a 320 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5)))))) := by
  rw [show (320:ℕ) = 2*160 by decide, atomMul,decomp160]
private theorem decomp336 (a : ℝ) : atom a 336 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7))))) := by
  rw [show (336:ℕ) = 2*168 by decide, atomMul,decomp168]
private theorem decomp45 (a : ℝ) : atom a 45 = atom a 3 * (atom a 3 * (atom a 5)) := by
  rw [show (45:ℕ) = 3*15 by decide, atomMul,decomp15]
private theorem decomp90 (a : ℝ) : atom a 90 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))) := by
  rw [show (90:ℕ) = 2*45 by decide, atomMul,decomp45]
private theorem decomp180 (a : ℝ) : atom a 180 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5)))) := by
  rw [show (180:ℕ) = 2*90 by decide, atomMul,decomp90]
private theorem decomp360 (a : ℝ) : atom a 360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))))) := by
  rw [show (360:ℕ) = 2*180 by decide, atomMul,decomp180]
private theorem decomp384 (a : ℝ) : atom a 384 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3))))))) := by
  rw [show (384:ℕ) = 2*192 by decide, atomMul,decomp192]
private theorem decomp25 (a : ℝ) : atom a 25 = atom a 5 * (atom a 5) := by
  rw [show (25:ℕ) = 5*5 by decide, atomMul]
private theorem decomp50 (a : ℝ) : atom a 50 = atom a 2 * (atom a 5 * (atom a 5)) := by
  rw [show (50:ℕ) = 2*25 by decide, atomMul,decomp25]
private theorem decomp100 (a : ℝ) : atom a 100 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5))) := by
  rw [show (100:ℕ) = 2*50 by decide, atomMul,decomp50]
private theorem decomp200 (a : ℝ) : atom a 200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5)))) := by
  rw [show (200:ℕ) = 2*100 by decide, atomMul,decomp100]
private theorem decomp400 (a : ℝ) : atom a 400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5))))) := by
  rw [show (400:ℕ) = 2*200 by decide, atomMul,decomp200]
private theorem decomp448 (a : ℝ) : atom a 448 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7)))))) := by
  rw [show (448:ℕ) = 2*224 by decide, atomMul,decomp224]
private theorem decomp480 (a : ℝ) : atom a 480 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5)))))) := by
  rw [show (480:ℕ) = 2*240 by decide, atomMul,decomp240]
private theorem decomp63 (a : ℝ) : atom a 63 = atom a 3 * (atom a 3 * (atom a 7)) := by
  rw [show (63:ℕ) = 3*21 by decide, atomMul,decomp21]
private theorem decomp126 (a : ℝ) : atom a 126 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 7))) := by
  rw [show (126:ℕ) = 2*63 by decide, atomMul,decomp63]
private theorem decomp252 (a : ℝ) : atom a 252 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7)))) := by
  rw [show (252:ℕ) = 2*126 by decide, atomMul,decomp126]
private theorem decomp504 (a : ℝ) : atom a 504 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7))))) := by
  rw [show (504:ℕ) = 2*252 by decide, atomMul,decomp252]
private theorem decomp560 (a : ℝ) : atom a 560 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7))))) := by
  rw [show (560:ℕ) = 2*280 by decide, atomMul,decomp280]
private theorem decomp576 (a : ℝ) : atom a 576 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))))))) := by
  rw [show (576:ℕ) = 2*288 by decide, atomMul,decomp288]
private theorem decomp640 (a : ℝ) : atom a 640 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5))))))) := by
  rw [show (640:ℕ) = 2*320 by decide, atomMul,decomp320]
private theorem decomp672 (a : ℝ) : atom a 672 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7)))))) := by
  rw [show (672:ℕ) = 2*336 by decide, atomMul,decomp336]
private theorem decomp720 (a : ℝ) : atom a 720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5)))))) := by
  rw [show (720:ℕ) = 2*360 by decide, atomMul,decomp360]
private theorem decomp768 (a : ℝ) : atom a 768 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3)))))))) := by
  rw [show (768:ℕ) = 2*384 by decide, atomMul,decomp384]
private theorem decomp49 (a : ℝ) : atom a 49 = atom a 7 * (atom a 7) := by
  rw [show (49:ℕ) = 7*7 by decide, atomMul]
private theorem decomp98 (a : ℝ) : atom a 98 = atom a 2 * (atom a 7 * (atom a 7)) := by
  rw [show (98:ℕ) = 2*49 by decide, atomMul,decomp49]
private theorem decomp196 (a : ℝ) : atom a 196 = atom a 2 * (atom a 2 * (atom a 7 * (atom a 7))) := by
  rw [show (196:ℕ) = 2*98 by decide, atomMul,decomp98]
private theorem decomp392 (a : ℝ) : atom a 392 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7)))) := by
  rw [show (392:ℕ) = 2*196 by decide, atomMul,decomp196]
private theorem decomp784 (a : ℝ) : atom a 784 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7))))) := by
  rw [show (784:ℕ) = 2*392 by decide, atomMul,decomp392]
private theorem decomp800 (a : ℝ) : atom a 800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5)))))) := by
  rw [show (800:ℕ) = 2*400 by decide, atomMul,decomp400]
private theorem decomp105 (a : ℝ) : atom a 105 = atom a 3 * (atom a 5 * (atom a 7)) := by
  rw [show (105:ℕ) = 3*35 by decide, atomMul,decomp35]
private theorem decomp210 (a : ℝ) : atom a 210 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 7))) := by
  rw [show (210:ℕ) = 2*105 by decide, atomMul,decomp105]
private theorem decomp420 (a : ℝ) : atom a 420 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7)))) := by
  rw [show (420:ℕ) = 2*210 by decide, atomMul,decomp210]
private theorem decomp840 (a : ℝ) : atom a 840 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7))))) := by
  rw [show (840:ℕ) = 2*420 by decide, atomMul,decomp420]
private theorem decomp27 (a : ℝ) : atom a 27 = atom a 3 * (atom a 3 * (atom a 3)) := by
  rw [show (27:ℕ) = 3*9 by decide, atomMul,decomp9]
private theorem decomp54 (a : ℝ) : atom a 54 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))) := by
  rw [show (54:ℕ) = 2*27 by decide, atomMul,decomp27]
private theorem decomp108 (a : ℝ) : atom a 108 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3)))) := by
  rw [show (108:ℕ) = 2*54 by decide, atomMul,decomp54]
private theorem decomp216 (a : ℝ) : atom a 216 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))))) := by
  rw [show (216:ℕ) = 2*108 by decide, atomMul,decomp108]
private theorem decomp432 (a : ℝ) : atom a 432 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3)))))) := by
  rw [show (432:ℕ) = 2*216 by decide, atomMul,decomp216]
private theorem decomp864 (a : ℝ) : atom a 864 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))))))) := by
  rw [show (864:ℕ) = 2*432 by decide, atomMul,decomp432]
private theorem decomp896 (a : ℝ) : atom a 896 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7))))))) := by
  rw [show (896:ℕ) = 2*448 by decide, atomMul,decomp448]
private theorem decomp960 (a : ℝ) : atom a 960 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5))))))) := by
  rw [show (960:ℕ) = 2*480 by decide, atomMul,decomp480]
private theorem decomp1008 (a : ℝ) : atom a 1008 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7)))))) := by
  rw [show (1008:ℕ) = 2*504 by decide, atomMul,decomp504]
private theorem decomp1120 (a : ℝ) : atom a 1120 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7)))))) := by
  rw [show (1120:ℕ) = 2*560 by decide, atomMul,decomp560]
private theorem decomp1152 (a : ℝ) : atom a 1152 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3)))))))) := by
  rw [show (1152:ℕ) = 2*576 by decide, atomMul,decomp576]
private theorem decomp75 (a : ℝ) : atom a 75 = atom a 3 * (atom a 5 * (atom a 5)) := by
  rw [show (75:ℕ) = 3*25 by decide, atomMul,decomp25]
private theorem decomp150 (a : ℝ) : atom a 150 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5))) := by
  rw [show (150:ℕ) = 2*75 by decide, atomMul,decomp75]
private theorem decomp300 (a : ℝ) : atom a 300 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5)))) := by
  rw [show (300:ℕ) = 2*150 by decide, atomMul,decomp150]
private theorem decomp600 (a : ℝ) : atom a 600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5))))) := by
  rw [show (600:ℕ) = 2*300 by decide, atomMul,decomp300]
private theorem decomp1200 (a : ℝ) : atom a 1200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5)))))) := by
  rw [show (1200:ℕ) = 2*600 by decide, atomMul,decomp600]
private theorem decomp1280 (a : ℝ) : atom a 1280 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5)))))))) := by
  rw [show (1280:ℕ) = 2*640 by decide, atomMul,decomp640]
private theorem decomp1344 (a : ℝ) : atom a 1344 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7))))))) := by
  rw [show (1344:ℕ) = 2*672 by decide, atomMul,decomp672]
private theorem decomp1440 (a : ℝ) : atom a 1440 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))))))) := by
  rw [show (1440:ℕ) = 2*720 by decide, atomMul,decomp720]
private theorem decomp1568 (a : ℝ) : atom a 1568 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7)))))) := by
  rw [show (1568:ℕ) = 2*784 by decide, atomMul,decomp784]
private theorem decomp1600 (a : ℝ) : atom a 1600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5))))))) := by
  rw [show (1600:ℕ) = 2*800 by decide, atomMul,decomp800]
private theorem decomp1680 (a : ℝ) : atom a 1680 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7)))))) := by
  rw [show (1680:ℕ) = 2*840 by decide, atomMul,decomp840]
private theorem decomp1728 (a : ℝ) : atom a 1728 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3)))))))) := by
  rw [show (1728:ℕ) = 2*864 by decide, atomMul,decomp864]
private theorem decomp1792 (a : ℝ) : atom a 1792 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7)))))))) := by
  rw [show (1792:ℕ) = 2*896 by decide, atomMul,decomp896]
private theorem decomp1920 (a : ℝ) : atom a 1920 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5)))))))) := by
  rw [show (1920:ℕ) = 2*960 by decide, atomMul,decomp960]
private theorem decomp2016 (a : ℝ) : atom a 2016 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7))))))) := by
  rw [show (2016:ℕ) = 2*1008 by decide, atomMul,decomp1008]
private theorem decomp2240 (a : ℝ) : atom a 2240 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7))))))) := by
  rw [show (2240:ℕ) = 2*1120 by decide, atomMul,decomp1120]
private theorem decomp2304 (a : ℝ) : atom a 2304 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))))))))) := by
  rw [show (2304:ℕ) = 2*1152 by decide, atomMul,decomp1152]
private theorem decomp147 (a : ℝ) : atom a 147 = atom a 3 * (atom a 7 * (atom a 7)) := by
  rw [show (147:ℕ) = 3*49 by decide, atomMul,decomp49]
private theorem decomp294 (a : ℝ) : atom a 294 = atom a 2 * (atom a 3 * (atom a 7 * (atom a 7))) := by
  rw [show (294:ℕ) = 2*147 by decide, atomMul,decomp147]
private theorem decomp588 (a : ℝ) : atom a 588 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7)))) := by
  rw [show (588:ℕ) = 2*294 by decide, atomMul,decomp294]
private theorem decomp1176 (a : ℝ) : atom a 1176 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7))))) := by
  rw [show (1176:ℕ) = 2*588 by decide, atomMul,decomp588]
private theorem decomp2352 (a : ℝ) : atom a 2352 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7)))))) := by
  rw [show (2352:ℕ) = 2*1176 by decide, atomMul,decomp1176]
private theorem decomp2400 (a : ℝ) : atom a 2400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5))))))) := by
  rw [show (2400:ℕ) = 2*1200 by decide, atomMul,decomp1200]
private theorem decomp2688 (a : ℝ) : atom a 2688 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7)))))))) := by
  rw [show (2688:ℕ) = 2*1344 by decide, atomMul,decomp1344]
private theorem decomp175 (a : ℝ) : atom a 175 = atom a 5 * (atom a 5 * (atom a 7)) := by
  rw [show (175:ℕ) = 5*35 by decide, atomMul,decomp35]
private theorem decomp350 (a : ℝ) : atom a 350 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 7))) := by
  rw [show (350:ℕ) = 2*175 by decide, atomMul,decomp175]
private theorem decomp700 (a : ℝ) : atom a 700 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7)))) := by
  rw [show (700:ℕ) = 2*350 by decide, atomMul,decomp350]
private theorem decomp1400 (a : ℝ) : atom a 1400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7))))) := by
  rw [show (1400:ℕ) = 2*700 by decide, atomMul,decomp700]
private theorem decomp2800 (a : ℝ) : atom a 2800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7)))))) := by
  rw [show (2800:ℕ) = 2*1400 by decide, atomMul,decomp1400]
private theorem decomp2880 (a : ℝ) : atom a 2880 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5)))))))) := by
  rw [show (2880:ℕ) = 2*1440 by decide, atomMul,decomp1440]
private theorem decomp3136 (a : ℝ) : atom a 3136 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7))))))) := by
  rw [show (3136:ℕ) = 2*1568 by decide, atomMul,decomp1568]
private theorem decomp3200 (a : ℝ) : atom a 3200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5)))))))) := by
  rw [show (3200:ℕ) = 2*1600 by decide, atomMul,decomp1600]
private theorem decomp3360 (a : ℝ) : atom a 3360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7))))))) := by
  rw [show (3360:ℕ) = 2*1680 by decide, atomMul,decomp1680]
private theorem decomp3456 (a : ℝ) : atom a 3456 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3))))))))) := by
  rw [show (3456:ℕ) = 2*1728 by decide, atomMul,decomp1728]
private theorem decomp3840 (a : ℝ) : atom a 3840 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5))))))))) := by
  rw [show (3840:ℕ) = 2*1920 by decide, atomMul,decomp1920]
private theorem decomp245 (a : ℝ) : atom a 245 = atom a 5 * (atom a 7 * (atom a 7)) := by
  rw [show (245:ℕ) = 5*49 by decide, atomMul,decomp49]
private theorem decomp490 (a : ℝ) : atom a 490 = atom a 2 * (atom a 5 * (atom a 7 * (atom a 7))) := by
  rw [show (490:ℕ) = 2*245 by decide, atomMul,decomp245]
private theorem decomp980 (a : ℝ) : atom a 980 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7)))) := by
  rw [show (980:ℕ) = 2*490 by decide, atomMul,decomp490]
private theorem decomp1960 (a : ℝ) : atom a 1960 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7))))) := by
  rw [show (1960:ℕ) = 2*980 by decide, atomMul,decomp980]
private theorem decomp3920 (a : ℝ) : atom a 3920 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7)))))) := by
  rw [show (3920:ℕ) = 2*1960 by decide, atomMul,decomp1960]
private theorem decomp4032 (a : ℝ) : atom a 4032 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7)))))))) := by
  rw [show (4032:ℕ) = 2*2016 by decide, atomMul,decomp2016]
private theorem decomp135 (a : ℝ) : atom a 135 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))) := by
  rw [show (135:ℕ) = 3*45 by decide, atomMul,decomp45]
private theorem decomp270 (a : ℝ) : atom a 270 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))) := by
  rw [show (270:ℕ) = 2*135 by decide, atomMul,decomp135]
private theorem decomp540 (a : ℝ) : atom a 540 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))) := by
  rw [show (540:ℕ) = 2*270 by decide, atomMul,decomp270]
private theorem decomp1080 (a : ℝ) : atom a 1080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))) := by
  rw [show (1080:ℕ) = 2*540 by decide, atomMul,decomp540]
private theorem decomp2160 (a : ℝ) : atom a 2160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))) := by
  rw [show (2160:ℕ) = 2*1080 by decide, atomMul,decomp1080]
private theorem decomp4320 (a : ℝ) : atom a 4320 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5)))))))) := by
  rw [show (4320:ℕ) = 2*2160 by decide, atomMul,decomp2160]
private theorem decomp4480 (a : ℝ) : atom a 4480 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (4480:ℕ) = 2*2240 by decide, atomMul,decomp2240]
private theorem decomp4704 (a : ℝ) : atom a 4704 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7))))))) := by
  rw [show (4704:ℕ) = 2*2352 by decide, atomMul,decomp2352]
private theorem decomp4800 (a : ℝ) : atom a 4800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5)))))))) := by
  rw [show (4800:ℕ) = 2*2400 by decide, atomMul,decomp2400]
private theorem decomp5376 (a : ℝ) : atom a 5376 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7))))))))) := by
  rw [show (5376:ℕ) = 2*2688 by decide, atomMul,decomp2688]
private theorem decomp5600 (a : ℝ) : atom a 5600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7))))))) := by
  rw [show (5600:ℕ) = 2*2800 by decide, atomMul,decomp2800]
private theorem decomp5760 (a : ℝ) : atom a 5760 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))))))))) := by
  rw [show (5760:ℕ) = 2*2880 by decide, atomMul,decomp2880]
private theorem decomp189 (a : ℝ) : atom a 189 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))) := by
  rw [show (189:ℕ) = 3*63 by decide, atomMul,decomp63]
private theorem decomp378 (a : ℝ) : atom a 378 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))) := by
  rw [show (378:ℕ) = 2*189 by decide, atomMul,decomp189]
private theorem decomp756 (a : ℝ) : atom a 756 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))) := by
  rw [show (756:ℕ) = 2*378 by decide, atomMul,decomp378]
private theorem decomp1512 (a : ℝ) : atom a 1512 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))) := by
  rw [show (1512:ℕ) = 2*756 by decide, atomMul,decomp756]
private theorem decomp3024 (a : ℝ) : atom a 3024 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))) := by
  rw [show (3024:ℕ) = 2*1512 by decide, atomMul,decomp1512]
private theorem decomp6048 (a : ℝ) : atom a 6048 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7)))))))) := by
  rw [show (6048:ℕ) = 2*3024 by decide, atomMul,decomp3024]
private theorem decomp6272 (a : ℝ) : atom a 6272 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (6272:ℕ) = 2*3136 by decide, atomMul,decomp3136]
private theorem decomp6400 (a : ℝ) : atom a 6400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5))))))))) := by
  rw [show (6400:ℕ) = 2*3200 by decide, atomMul,decomp3200]
private theorem decomp6720 (a : ℝ) : atom a 6720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (6720:ℕ) = 2*3360 by decide, atomMul,decomp3360]
private theorem decomp225 (a : ℝ) : atom a 225 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))) := by
  rw [show (225:ℕ) = 3*75 by decide, atomMul,decomp75]
private theorem decomp450 (a : ℝ) : atom a 450 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))) := by
  rw [show (450:ℕ) = 2*225 by decide, atomMul,decomp225]
private theorem decomp900 (a : ℝ) : atom a 900 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))) := by
  rw [show (900:ℕ) = 2*450 by decide, atomMul,decomp450]
private theorem decomp1800 (a : ℝ) : atom a 1800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))) := by
  rw [show (1800:ℕ) = 2*900 by decide, atomMul,decomp900]
private theorem decomp3600 (a : ℝ) : atom a 3600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))))) := by
  rw [show (3600:ℕ) = 2*1800 by decide, atomMul,decomp1800]
private theorem decomp7200 (a : ℝ) : atom a 7200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))))) := by
  rw [show (7200:ℕ) = 2*3600 by decide, atomMul,decomp3600]
private theorem decomp7840 (a : ℝ) : atom a 7840 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7))))))) := by
  rw [show (7840:ℕ) = 2*3920 by decide, atomMul,decomp3920]
private theorem decomp8064 (a : ℝ) : atom a 8064 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7))))))))) := by
  rw [show (8064:ℕ) = 2*4032 by decide, atomMul,decomp4032]
private theorem decomp8640 (a : ℝ) : atom a 8640 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5))))))))) := by
  rw [show (8640:ℕ) = 2*4320 by decide, atomMul,decomp4320]
private theorem decomp8960 (a : ℝ) : atom a 8960 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7))))))))) := by
  rw [show (8960:ℕ) = 2*4480 by decide, atomMul,decomp4480]
private theorem decomp9408 (a : ℝ) : atom a 9408 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (9408:ℕ) = 2*4704 by decide, atomMul,decomp4704]
private theorem decomp9600 (a : ℝ) : atom a 9600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5))))))))) := by
  rw [show (9600:ℕ) = 2*4800 by decide, atomMul,decomp4800]
private theorem decomp315 (a : ℝ) : atom a 315 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))) := by
  rw [show (315:ℕ) = 3*105 by decide, atomMul,decomp105]
private theorem decomp630 (a : ℝ) : atom a 630 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))) := by
  rw [show (630:ℕ) = 2*315 by decide, atomMul,decomp315]
private theorem decomp1260 (a : ℝ) : atom a 1260 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))) := by
  rw [show (1260:ℕ) = 2*630 by decide, atomMul,decomp630]
private theorem decomp2520 (a : ℝ) : atom a 2520 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))) := by
  rw [show (2520:ℕ) = 2*1260 by decide, atomMul,decomp1260]
private theorem decomp5040 (a : ℝ) : atom a 5040 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))))) := by
  rw [show (5040:ℕ) = 2*2520 by decide, atomMul,decomp2520]
private theorem decomp10080 (a : ℝ) : atom a 10080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (10080:ℕ) = 2*5040 by decide, atomMul,decomp5040]
private theorem decomp11200 (a : ℝ) : atom a 11200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (11200:ℕ) = 2*5600 by decide, atomMul,decomp5600]
private theorem decomp11520 (a : ℝ) : atom a 11520 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5)))))))))) := by
  rw [show (11520:ℕ) = 2*5760 by decide, atomMul,decomp5760]
private theorem decomp735 (a : ℝ) : atom a 735 = atom a 3 * (atom a 5 * (atom a 7 * (atom a 7))) := by
  rw [show (735:ℕ) = 3*245 by decide, atomMul,decomp245]
private theorem decomp1470 (a : ℝ) : atom a 1470 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7)))) := by
  rw [show (1470:ℕ) = 2*735 by decide, atomMul,decomp735]
private theorem decomp2940 (a : ℝ) : atom a 2940 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7))))) := by
  rw [show (2940:ℕ) = 2*1470 by decide, atomMul,decomp1470]
private theorem decomp5880 (a : ℝ) : atom a 5880 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7)))))) := by
  rw [show (5880:ℕ) = 2*2940 by decide, atomMul,decomp2940]
private theorem decomp11760 (a : ℝ) : atom a 11760 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7))))))) := by
  rw [show (11760:ℕ) = 2*5880 by decide, atomMul,decomp5880]
private theorem decomp12096 (a : ℝ) : atom a 12096 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7))))))))) := by
  rw [show (12096:ℕ) = 2*6048 by decide, atomMul,decomp6048]
private theorem decomp12544 (a : ℝ) : atom a 12544 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7))))))))) := by
  rw [show (12544:ℕ) = 2*6272 by decide, atomMul,decomp6272]
private theorem decomp13440 (a : ℝ) : atom a 13440 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7))))))))) := by
  rw [show (13440:ℕ) = 2*6720 by decide, atomMul,decomp6720]
private theorem decomp441 (a : ℝ) : atom a 441 = atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))) := by
  rw [show (441:ℕ) = 3*147 by decide, atomMul,decomp147]
private theorem decomp882 (a : ℝ) : atom a 882 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))) := by
  rw [show (882:ℕ) = 2*441 by decide, atomMul,decomp441]
private theorem decomp1764 (a : ℝ) : atom a 1764 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))) := by
  rw [show (1764:ℕ) = 2*882 by decide, atomMul,decomp882]
private theorem decomp3528 (a : ℝ) : atom a 3528 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))) := by
  rw [show (3528:ℕ) = 2*1764 by decide, atomMul,decomp1764]
private theorem decomp7056 (a : ℝ) : atom a 7056 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))))) := by
  rw [show (7056:ℕ) = 2*3528 by decide, atomMul,decomp3528]
private theorem decomp14112 (a : ℝ) : atom a 14112 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (14112:ℕ) = 2*7056 by decide, atomMul,decomp7056]
private theorem decomp14400 (a : ℝ) : atom a 14400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5))))))))) := by
  rw [show (14400:ℕ) = 2*7200 by decide, atomMul,decomp7200]
private theorem decomp15680 (a : ℝ) : atom a 15680 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (15680:ℕ) = 2*7840 by decide, atomMul,decomp7840]
private theorem decomp16128 (a : ℝ) : atom a 16128 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7)))))))))) := by
  rw [show (16128:ℕ) = 2*8064 by decide, atomMul,decomp8064]
private theorem decomp525 (a : ℝ) : atom a 525 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 7))) := by
  rw [show (525:ℕ) = 3*175 by decide, atomMul,decomp175]
private theorem decomp1050 (a : ℝ) : atom a 1050 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7)))) := by
  rw [show (1050:ℕ) = 2*525 by decide, atomMul,decomp525]
private theorem decomp2100 (a : ℝ) : atom a 2100 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7))))) := by
  rw [show (2100:ℕ) = 2*1050 by decide, atomMul,decomp1050]
private theorem decomp4200 (a : ℝ) : atom a 4200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7)))))) := by
  rw [show (4200:ℕ) = 2*2100 by decide, atomMul,decomp2100]
private theorem decomp8400 (a : ℝ) : atom a 8400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7))))))) := by
  rw [show (8400:ℕ) = 2*4200 by decide, atomMul,decomp4200]
private theorem decomp16800 (a : ℝ) : atom a 16800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7)))))))) := by
  rw [show (16800:ℕ) = 2*8400 by decide, atomMul,decomp8400]
private theorem decomp18816 (a : ℝ) : atom a 18816 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7))))))))) := by
  rw [show (18816:ℕ) = 2*9408 by decide, atomMul,decomp9408]
private theorem decomp19200 (a : ℝ) : atom a 19200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5)))))))))) := by
  rw [show (19200:ℕ) = 2*9600 by decide, atomMul,decomp9600]
private theorem decomp20160 (a : ℝ) : atom a 20160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7))))))))) := by
  rw [show (20160:ℕ) = 2*10080 by decide, atomMul,decomp10080]
private theorem decomp22400 (a : ℝ) : atom a 22400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7))))))))) := by
  rw [show (22400:ℕ) = 2*11200 by decide, atomMul,decomp11200]
private theorem decomp23520 (a : ℝ) : atom a 23520 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (23520:ℕ) = 2*11760 by decide, atomMul,decomp11760]
private theorem decomp26880 (a : ℝ) : atom a 26880 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7)))))))))) := by
  rw [show (26880:ℕ) = 2*13440 by decide, atomMul,decomp13440]
private theorem decomp28224 (a : ℝ) : atom a 28224 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7))))))))) := by
  rw [show (28224:ℕ) = 2*14112 by decide, atomMul,decomp14112]
private theorem decomp28800 (a : ℝ) : atom a 28800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5)))))))))) := by
  rw [show (28800:ℕ) = 2*14400 by decide, atomMul,decomp14400]
private theorem decomp31360 (a : ℝ) : atom a 31360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7))))))))) := by
  rw [show (31360:ℕ) = 2*15680 by decide, atomMul,decomp15680]
private theorem decomp33600 (a : ℝ) : atom a 33600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7))))))))) := by
  rw [show (33600:ℕ) = 2*16800 by decide, atomMul,decomp16800]
private theorem decomp37632 (a : ℝ) : atom a 37632 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7)))))))))) := by
  rw [show (37632:ℕ) = 2*18816 by decide, atomMul,decomp18816]
private theorem decomp40320 (a : ℝ) : atom a 40320 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7)))))))))) := by
  rw [show (40320:ℕ) = 2*20160 by decide, atomMul,decomp20160]
private theorem decomp44800 (a : ℝ) : atom a 44800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7)))))))))) := by
  rw [show (44800:ℕ) = 2*22400 by decide, atomMul,decomp22400]
private theorem decomp47040 (a : ℝ) : atom a 47040 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7))))))))) := by
  rw [show (47040:ℕ) = 2*23520 by decide, atomMul,decomp23520]
private theorem decomp56448 (a : ℝ) : atom a 56448 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7)))))))))) := by
  rw [show (56448:ℕ) = 2*28224 by decide, atomMul,decomp28224]
private theorem decomp62720 (a : ℝ) : atom a 62720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7)))))))))) := by
  rw [show (62720:ℕ) = 2*31360 by decide, atomMul,decomp31360]
private theorem decomp67200 (a : ℝ) : atom a 67200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7)))))))))) := by
  rw [show (67200:ℕ) = 2*33600 by decide, atomMul,decomp33600]
private theorem decomp1225 (a : ℝ) : atom a 1225 = atom a 5 * (atom a 5 * (atom a 7 * (atom a 7))) := by
  rw [show (1225:ℕ) = 5*245 by decide, atomMul,decomp245]
private theorem decomp2450 (a : ℝ) : atom a 2450 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7)))) := by
  rw [show (2450:ℕ) = 2*1225 by decide, atomMul,decomp1225]
private theorem decomp4900 (a : ℝ) : atom a 4900 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7))))) := by
  rw [show (4900:ℕ) = 2*2450 by decide, atomMul,decomp2450]
private theorem decomp9800 (a : ℝ) : atom a 9800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7)))))) := by
  rw [show (9800:ℕ) = 2*4900 by decide, atomMul,decomp4900]
private theorem decomp19600 (a : ℝ) : atom a 19600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7))))))) := by
  rw [show (19600:ℕ) = 2*9800 by decide, atomMul,decomp9800]
private theorem decomp39200 (a : ℝ) : atom a 39200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7)))))))) := by
  rw [show (39200:ℕ) = 2*19600 by decide, atomMul,decomp19600]
private theorem decomp78400 (a : ℝ) : atom a 78400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7))))))))) := by
  rw [show (78400:ℕ) = 2*39200 by decide, atomMul,decomp39200]
theorem identity (a : ℝ) :
    42*obs 7 a - old 7 a*inc 7 a = 4*(total a rows + atom a 11760 * (1-atom a 2)^3) := by
  simp only [obs,old,inc,Study03.total,Study03.off,Fin.sum_univ_succ]
  norm_num [kernel,aaDen]
  simp only [rows,total,decomp4, decomp6, decomp8, decomp10, decomp12, decomp14, decomp15, decomp16, decomp20, decomp21, decomp24, decomp28, decomp30, decomp32, decomp35, decomp40, decomp42, decomp48, decomp56, decomp64, decomp72, decomp80, decomp96, decomp112, decomp120, decomp128, decomp144, decomp160, decomp168, decomp192, decomp224, decomp240, decomp280, decomp288, decomp320, decomp336, decomp360, decomp384, decomp400, decomp448, decomp480, decomp504, decomp560, decomp576, decomp640, decomp672, decomp720, decomp768, decomp784, decomp800, decomp840, decomp864, decomp896, decomp960, decomp1008, decomp1120, decomp1152, decomp1200, decomp1280, decomp1344, decomp1440, decomp1568, decomp1600, decomp1680, decomp1728, decomp1792, decomp1920, decomp2016, decomp2240, decomp2304, decomp2352, decomp2400, decomp2688, decomp2800, decomp2880, decomp3136, decomp3200, decomp3360, decomp3456, decomp3840, decomp3920, decomp4032, decomp4320, decomp4480, decomp4704, decomp4800, decomp5376, decomp5600, decomp5760, decomp6048, decomp6272, decomp6400, decomp6720, decomp7200, decomp7840, decomp8064, decomp8640, decomp8960, decomp9408, decomp9600, decomp10080, decomp11200, decomp11520, decomp11760, decomp12096, decomp12544, decomp13440, decomp14112, decomp14400, decomp15680, decomp16128, decomp16800, decomp18816, decomp19200, decomp20160, decomp22400, decomp23520, decomp26880, decomp28224, decomp28800, decomp31360, decomp33600, decomp37632, decomp40320, decomp44800, decomp47040, decomp56448, decomp62720, decomp67200, decomp78400]
  push_cast
  ring
theorem score8 {a : ℝ} (ha : 0 < a) : 1 < nScore a 8 := by
  have ht := certified test ha
  have b : 0 < atom a 11760 := by unfold atom; positivity
  have l : atom a 2 < 1 := rpow_lt_one (by norm_num) (by norm_num) ha
  have u := mul_pos b (pow_pos (sub_pos.mpr l) 3)
  rw [above (by decide : 4 ≤ 8) a]
  norm_num
  linarith only [identity a, ht, u]
#print axioms score8
end Direct8
