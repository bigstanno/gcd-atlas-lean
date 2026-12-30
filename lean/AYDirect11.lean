import AYScore
noncomputable section
namespace Direct11
open Seven Pairing.Work.Growth Finset Real
open Pairing.Board (nScore)
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
def rows : List Row := [
  (484,40,0),
  (726,0,8),
  (968,0,7),
  (1089,42,0),
  (1210,0,7),
  (1452,0,19),
  (1694,0,6),
  (1815,0,5),
  (1936,77,0),
  (2178,0,16),
  (2420,0,17),
  (2541,0,4),
  (2904,0,27),
  (3025,43,0),
  (3267,0,4),
  (3388,0,9),
  (3630,0,24),
  (3872,0,10),
  (4235,0,3),
  (4356,150,0),
  (4840,0,24),
  (5082,0,16),
  (5445,0,8),
  (5808,0,30),
  (5929,44,0),
  (6050,0,7),
  (6534,0,18),
  (6776,0,12),
  (7260,0,44),
  (7623,0,6),
  (7744,126,0),
  (8470,0,14),
  (8712,0,33),
  (9075,0,4),
  (9680,0,27),
  (9801,86,0),
  (10164,0,23),
  (10890,0,32),
  (11616,0,23),
  (11858,0,2),
  (12100,163,0),
  (12705,0,10),
  (13068,0,25),
  (13552,0,13),
  (14520,0,50),
  (15246,0,21),
  (15488,0,3),
  (16335,0,9),
  (16940,0,21),
  (17424,59,0),
  (17787,0,2),
  (18150,0,16),
  (19360,0,21),
  (19602,0,10),
  (20328,0,23),
  (21175,0,3),
  (21780,0,45),
  (22869,0,7),
  (23232,0,12),
  (23716,42,0),
  (24200,0,17),
  (25410,0,25),
  (26136,0,22),
  (27104,0,8),
  (27225,40,0),
  (29040,0,41),
  (29403,0,1),
  (29645,0,2),
  (30250,0,2),
  (30492,0,20),
  (30976,0,1),
  (32670,0,24),
  (33880,0,21),
  (34848,0,18),
  (35574,0,4),
  (36300,0,22),
  (38115,0,10),
  (38720,0,11),
  (39204,80,0),
  (40656,0,18),
  (42350,0,9),
  (43560,0,40),
  (45738,0,13),
  (46464,0,4),
  (47432,0,4),
  (48400,75,0),
  (49005,0,4),
  (50820,0,27),
  (52272,0,16),
  (53361,42,0),
  (54208,0,5),
  (54450,0,15),
  (58080,0,24),
  (58806,0,2),
  (59290,0,4),
  (60500,0,3),
  (60984,0,19),
  (63525,0,3),
  (65340,0,25),
  (67760,0,17),
  (68607,0,3),
  (69696,81,0),
  (71148,0,4),
  (72600,0,18),
  (76230,0,21),
  (77440,0,4),
  (78408,0,8),
  (81312,0,10),
  (81675,0,3),
  (84700,0,10),
  (87120,0,28),
  (88935,0,2),
  (90750,0,2),
  (91476,0,11),
  (92928,0,1),
  (94864,42,0),
  (96800,0,9),
  (98010,0,9),
  (101640,0,22),
  (104544,0,8),
  (106722,0,4),
  (108416,0,2),
  (108900,119,0),
  (114345,0,6),
  (116160,0,10),
  (117612,0,2),
  (118580,0,4),
  (121000,0,2),
  (121968,0,12),
  (127050,0,8),
  (130680,0,18),
  (135520,0,10),
  (137214,0,5),
  (139392,0,3),
  (142296,0,4),
  (145200,0,11),
  (147015,0,1),
  (148225,44,0),
  (152460,0,18),
  (154880,0,1),
  (156816,40,0),
  (160083,0,2),
  (162624,0,5),
  (163350,0,7),
  (169400,0,8),
  (174240,0,13),
  (177870,0,4),
  (181500,0,2),
  (182952,0,9),
  (189728,0,2),
  (190575,0,2),
  (193600,86,0),
  (196020,0,7),
  (203280,0,13),
  (205821,0,1),
  (209088,0,4),
  (211750,0,1),
  (213444,42,0),
  (216832,0,1),
  (217800,0,10),
  (228690,0,10),
  (232320,0,2),
  (235224,0,2),
  (237160,0,4),
  (242000,0,1),
  (243936,0,6),
  (245025,44,0),
  (254100,0,6),
  (261360,0,10),
  (266805,0,2),
  (271040,0,5),
  (272250,0,1),
  (274428,0,3),
  (278784,0,1),
  (284592,0,2),
  (290400,0,3),
  (294030,0,2),
  (296450,0,2),
  (304920,0,12),
  (313632,0,2),
  (320166,0,2),
  (325248,0,1),
  (326700,0,5),
  (338800,0,5),
  (343035,0,2),
  (348480,0,5),
  (355740,0,2),
  (365904,0,4),
  (379456,44,0),
  (381150,0,5),
  (387200,0,1),
  (392040,0,4),
  (406560,0,3),
  (411642,0,1),
  (418176,0,1),
  (423500,0,1),
  (426888,0,2),
  (435600,0,5),
  (457380,0,4),
  (470448,0,1),
  (474320,0,2),
  (480249,44,0),
  (487872,0,2),
  (490050,0,2),
  (508200,0,1),
  (522720,0,2),
  (533610,0,2),
  (542080,0,1),
  (544500,0,1),
  (548856,0,2),
  (588060,0,1),
  (592900,44,0),
  (609840,0,5),
  (627264,44,0),
  (653400,0,1),
  (677600,0,1),
  (686070,0,2),
  (696960,0,1),
  (762300,0,2),
  (784080,0,2),
  (871200,0,1),
  (980100,44,0)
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
private theorem decomp22 (a : ℝ) : atom a 22 = atom a 2 * (atom a 11) := by
  rw [show (22:ℕ) = 2*11 by decide, atomMul]
private theorem decomp24 (a : ℝ) : atom a 24 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3))) := by
  rw [show (24:ℕ) = 2*12 by decide, atomMul,decomp12]
private theorem decomp28 (a : ℝ) : atom a 28 = atom a 2 * (atom a 2 * (atom a 7)) := by
  rw [show (28:ℕ) = 2*14 by decide, atomMul,decomp14]
private theorem decomp30 (a : ℝ) : atom a 30 = atom a 2 * (atom a 3 * (atom a 5)) := by
  rw [show (30:ℕ) = 2*15 by decide, atomMul,decomp15]
private theorem decomp33 (a : ℝ) : atom a 33 = atom a 3 * (atom a 11) := by
  rw [show (33:ℕ) = 3*11 by decide, atomMul]
private theorem decomp35 (a : ℝ) : atom a 35 = atom a 5 * (atom a 7) := by
  rw [show (35:ℕ) = 5*7 by decide, atomMul]
private theorem decomp36 (a : ℝ) : atom a 36 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3))) := by
  rw [show (36:ℕ) = 2*18 by decide, atomMul,decomp18]
private theorem decomp40 (a : ℝ) : atom a 40 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5))) := by
  rw [show (40:ℕ) = 2*20 by decide, atomMul,decomp20]
private theorem decomp42 (a : ℝ) : atom a 42 = atom a 2 * (atom a 3 * (atom a 7)) := by
  rw [show (42:ℕ) = 2*21 by decide, atomMul,decomp21]
private theorem decomp44 (a : ℝ) : atom a 44 = atom a 2 * (atom a 2 * (atom a 11)) := by
  rw [show (44:ℕ) = 2*22 by decide, atomMul,decomp22]
private theorem decomp45 (a : ℝ) : atom a 45 = atom a 3 * (atom a 3 * (atom a 5)) := by
  rw [show (45:ℕ) = 3*15 by decide, atomMul,decomp15]
private theorem decomp55 (a : ℝ) : atom a 55 = atom a 5 * (atom a 11) := by
  rw [show (55:ℕ) = 5*11 by decide, atomMul]
private theorem decomp56 (a : ℝ) : atom a 56 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7))) := by
  rw [show (56:ℕ) = 2*28 by decide, atomMul,decomp28]
private theorem decomp63 (a : ℝ) : atom a 63 = atom a 3 * (atom a 3 * (atom a 7)) := by
  rw [show (63:ℕ) = 3*21 by decide, atomMul,decomp21]
private theorem decomp66 (a : ℝ) : atom a 66 = atom a 2 * (atom a 3 * (atom a 11)) := by
  rw [show (66:ℕ) = 2*33 by decide, atomMul,decomp33]
private theorem decomp70 (a : ℝ) : atom a 70 = atom a 2 * (atom a 5 * (atom a 7)) := by
  rw [show (70:ℕ) = 2*35 by decide, atomMul,decomp35]
private theorem decomp72 (a : ℝ) : atom a 72 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3)))) := by
  rw [show (72:ℕ) = 2*36 by decide, atomMul,decomp36]
private theorem decomp77 (a : ℝ) : atom a 77 = atom a 7 * (atom a 11) := by
  rw [show (77:ℕ) = 7*11 by decide, atomMul]
private theorem decomp88 (a : ℝ) : atom a 88 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 11))) := by
  rw [show (88:ℕ) = 2*44 by decide, atomMul,decomp44]
private theorem decomp90 (a : ℝ) : atom a 90 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))) := by
  rw [show (90:ℕ) = 2*45 by decide, atomMul,decomp45]
private theorem decomp99 (a : ℝ) : atom a 99 = atom a 3 * (atom a 3 * (atom a 11)) := by
  rw [show (99:ℕ) = 3*33 by decide, atomMul,decomp33]
private theorem decomp110 (a : ℝ) : atom a 110 = atom a 2 * (atom a 5 * (atom a 11)) := by
  rw [show (110:ℕ) = 2*55 by decide, atomMul,decomp55]
private theorem decomp121 (a : ℝ) : atom a 121 = atom a 11 * (atom a 11) := by
  rw [show (121:ℕ) = 11*11 by decide, atomMul]
private theorem decomp242 (a : ℝ) : atom a 242 = atom a 2 * (atom a 11 * (atom a 11)) := by
  rw [show (242:ℕ) = 2*121 by decide, atomMul,decomp121]
private theorem decomp484 (a : ℝ) : atom a 484 = atom a 2 * (atom a 2 * (atom a 11 * (atom a 11))) := by
  rw [show (484:ℕ) = 2*242 by decide, atomMul,decomp242]
private theorem decomp363 (a : ℝ) : atom a 363 = atom a 3 * (atom a 11 * (atom a 11)) := by
  rw [show (363:ℕ) = 3*121 by decide, atomMul,decomp121]
private theorem decomp726 (a : ℝ) : atom a 726 = atom a 2 * (atom a 3 * (atom a 11 * (atom a 11))) := by
  rw [show (726:ℕ) = 2*363 by decide, atomMul,decomp363]
private theorem decomp968 (a : ℝ) : atom a 968 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11)))) := by
  rw [show (968:ℕ) = 2*484 by decide, atomMul,decomp484]
private theorem decomp1089 (a : ℝ) : atom a 1089 = atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))) := by
  rw [show (1089:ℕ) = 3*363 by decide, atomMul,decomp363]
private theorem decomp605 (a : ℝ) : atom a 605 = atom a 5 * (atom a 11 * (atom a 11)) := by
  rw [show (605:ℕ) = 5*121 by decide, atomMul,decomp121]
private theorem decomp1210 (a : ℝ) : atom a 1210 = atom a 2 * (atom a 5 * (atom a 11 * (atom a 11))) := by
  rw [show (1210:ℕ) = 2*605 by decide, atomMul,decomp605]
private theorem decomp1452 (a : ℝ) : atom a 1452 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11)))) := by
  rw [show (1452:ℕ) = 2*726 by decide, atomMul,decomp726]
private theorem decomp847 (a : ℝ) : atom a 847 = atom a 7 * (atom a 11 * (atom a 11)) := by
  rw [show (847:ℕ) = 7*121 by decide, atomMul,decomp121]
private theorem decomp1694 (a : ℝ) : atom a 1694 = atom a 2 * (atom a 7 * (atom a 11 * (atom a 11))) := by
  rw [show (1694:ℕ) = 2*847 by decide, atomMul,decomp847]
private theorem decomp1815 (a : ℝ) : atom a 1815 = atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))) := by
  rw [show (1815:ℕ) = 3*605 by decide, atomMul,decomp605]
private theorem decomp1936 (a : ℝ) : atom a 1936 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11))))) := by
  rw [show (1936:ℕ) = 2*968 by decide, atomMul,decomp968]
private theorem decomp2178 (a : ℝ) : atom a 2178 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))) := by
  rw [show (2178:ℕ) = 2*1089 by decide, atomMul,decomp1089]
private theorem decomp2420 (a : ℝ) : atom a 2420 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11)))) := by
  rw [show (2420:ℕ) = 2*1210 by decide, atomMul,decomp1210]
private theorem decomp2541 (a : ℝ) : atom a 2541 = atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))) := by
  rw [show (2541:ℕ) = 3*847 by decide, atomMul,decomp847]
private theorem decomp2904 (a : ℝ) : atom a 2904 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11))))) := by
  rw [show (2904:ℕ) = 2*1452 by decide, atomMul,decomp1452]
private theorem decomp3025 (a : ℝ) : atom a 3025 = atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))) := by
  rw [show (3025:ℕ) = 5*605 by decide, atomMul,decomp605]
private theorem decomp3267 (a : ℝ) : atom a 3267 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))) := by
  rw [show (3267:ℕ) = 3*1089 by decide, atomMul,decomp1089]
private theorem decomp3388 (a : ℝ) : atom a 3388 = atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 11)))) := by
  rw [show (3388:ℕ) = 2*1694 by decide, atomMul,decomp1694]
private theorem decomp3630 (a : ℝ) : atom a 3630 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))) := by
  rw [show (3630:ℕ) = 2*1815 by decide, atomMul,decomp1815]
private theorem decomp3872 (a : ℝ) : atom a 3872 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11)))))) := by
  rw [show (3872:ℕ) = 2*1936 by decide, atomMul,decomp1936]
private theorem decomp4235 (a : ℝ) : atom a 4235 = atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))) := by
  rw [show (4235:ℕ) = 5*847 by decide, atomMul,decomp847]
private theorem decomp4356 (a : ℝ) : atom a 4356 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))) := by
  rw [show (4356:ℕ) = 2*2178 by decide, atomMul,decomp2178]
private theorem decomp4840 (a : ℝ) : atom a 4840 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11))))) := by
  rw [show (4840:ℕ) = 2*2420 by decide, atomMul,decomp2420]
private theorem decomp5082 (a : ℝ) : atom a 5082 = atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))) := by
  rw [show (5082:ℕ) = 2*2541 by decide, atomMul,decomp2541]
private theorem decomp5445 (a : ℝ) : atom a 5445 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))) := by
  rw [show (5445:ℕ) = 3*1815 by decide, atomMul,decomp1815]
private theorem decomp5808 (a : ℝ) : atom a 5808 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11)))))) := by
  rw [show (5808:ℕ) = 2*2904 by decide, atomMul,decomp2904]
private theorem decomp5929 (a : ℝ) : atom a 5929 = atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))) := by
  rw [show (5929:ℕ) = 7*847 by decide, atomMul,decomp847]
private theorem decomp6050 (a : ℝ) : atom a 6050 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))) := by
  rw [show (6050:ℕ) = 2*3025 by decide, atomMul,decomp3025]
private theorem decomp6534 (a : ℝ) : atom a 6534 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))) := by
  rw [show (6534:ℕ) = 2*3267 by decide, atomMul,decomp3267]
private theorem decomp6776 (a : ℝ) : atom a 6776 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (6776:ℕ) = 2*3388 by decide, atomMul,decomp3388]
private theorem decomp7260 (a : ℝ) : atom a 7260 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))) := by
  rw [show (7260:ℕ) = 2*3630 by decide, atomMul,decomp3630]
private theorem decomp7623 (a : ℝ) : atom a 7623 = atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))) := by
  rw [show (7623:ℕ) = 3*2541 by decide, atomMul,decomp2541]
private theorem decomp7744 (a : ℝ) : atom a 7744 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11))))))) := by
  rw [show (7744:ℕ) = 2*3872 by decide, atomMul,decomp3872]
private theorem decomp8470 (a : ℝ) : atom a 8470 = atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))) := by
  rw [show (8470:ℕ) = 2*4235 by decide, atomMul,decomp4235]
private theorem decomp8712 (a : ℝ) : atom a 8712 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))) := by
  rw [show (8712:ℕ) = 2*4356 by decide, atomMul,decomp4356]
private theorem decomp9075 (a : ℝ) : atom a 9075 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))) := by
  rw [show (9075:ℕ) = 3*3025 by decide, atomMul,decomp3025]
private theorem decomp9680 (a : ℝ) : atom a 9680 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (9680:ℕ) = 2*4840 by decide, atomMul,decomp4840]
private theorem decomp9801 (a : ℝ) : atom a 9801 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))) := by
  rw [show (9801:ℕ) = 3*3267 by decide, atomMul,decomp3267]
private theorem decomp10164 (a : ℝ) : atom a 10164 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (10164:ℕ) = 2*5082 by decide, atomMul,decomp5082]
private theorem decomp10890 (a : ℝ) : atom a 10890 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))) := by
  rw [show (10890:ℕ) = 2*5445 by decide, atomMul,decomp5445]
private theorem decomp11616 (a : ℝ) : atom a 11616 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11))))))) := by
  rw [show (11616:ℕ) = 2*5808 by decide, atomMul,decomp5808]
private theorem decomp11858 (a : ℝ) : atom a 11858 = atom a 2 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))) := by
  rw [show (11858:ℕ) = 2*5929 by decide, atomMul,decomp5929]
private theorem decomp12100 (a : ℝ) : atom a 12100 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))) := by
  rw [show (12100:ℕ) = 2*6050 by decide, atomMul,decomp6050]
private theorem decomp12705 (a : ℝ) : atom a 12705 = atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))) := by
  rw [show (12705:ℕ) = 3*4235 by decide, atomMul,decomp4235]
private theorem decomp13068 (a : ℝ) : atom a 13068 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))) := by
  rw [show (13068:ℕ) = 2*6534 by decide, atomMul,decomp6534]
private theorem decomp13552 (a : ℝ) : atom a 13552 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (13552:ℕ) = 2*6776 by decide, atomMul,decomp6776]
private theorem decomp14520 (a : ℝ) : atom a 14520 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (14520:ℕ) = 2*7260 by decide, atomMul,decomp7260]
private theorem decomp15246 (a : ℝ) : atom a 15246 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (15246:ℕ) = 2*7623 by decide, atomMul,decomp7623]
private theorem decomp15488 (a : ℝ) : atom a 15488 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (15488:ℕ) = 2*7744 by decide, atomMul,decomp7744]
private theorem decomp16335 (a : ℝ) : atom a 16335 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))) := by
  rw [show (16335:ℕ) = 3*5445 by decide, atomMul,decomp5445]
private theorem decomp16940 (a : ℝ) : atom a 16940 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (16940:ℕ) = 2*8470 by decide, atomMul,decomp8470]
private theorem decomp17424 (a : ℝ) : atom a 17424 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))) := by
  rw [show (17424:ℕ) = 2*8712 by decide, atomMul,decomp8712]
private theorem decomp17787 (a : ℝ) : atom a 17787 = atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))) := by
  rw [show (17787:ℕ) = 3*5929 by decide, atomMul,decomp5929]
private theorem decomp18150 (a : ℝ) : atom a 18150 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))) := by
  rw [show (18150:ℕ) = 2*9075 by decide, atomMul,decomp9075]
private theorem decomp19360 (a : ℝ) : atom a 19360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (19360:ℕ) = 2*9680 by decide, atomMul,decomp9680]
private theorem decomp19602 (a : ℝ) : atom a 19602 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))) := by
  rw [show (19602:ℕ) = 2*9801 by decide, atomMul,decomp9801]
private theorem decomp20328 (a : ℝ) : atom a 20328 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (20328:ℕ) = 2*10164 by decide, atomMul,decomp10164]
private theorem decomp21175 (a : ℝ) : atom a 21175 = atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))) := by
  rw [show (21175:ℕ) = 5*4235 by decide, atomMul,decomp4235]
private theorem decomp21780 (a : ℝ) : atom a 21780 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (21780:ℕ) = 2*10890 by decide, atomMul,decomp10890]
private theorem decomp22869 (a : ℝ) : atom a 22869 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (22869:ℕ) = 3*7623 by decide, atomMul,decomp7623]
private theorem decomp23232 (a : ℝ) : atom a 23232 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (23232:ℕ) = 2*11616 by decide, atomMul,decomp11616]
private theorem decomp23716 (a : ℝ) : atom a 23716 = atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (23716:ℕ) = 2*11858 by decide, atomMul,decomp11858]
private theorem decomp24200 (a : ℝ) : atom a 24200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (24200:ℕ) = 2*12100 by decide, atomMul,decomp12100]
private theorem decomp25410 (a : ℝ) : atom a 25410 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (25410:ℕ) = 2*12705 by decide, atomMul,decomp12705]
private theorem decomp26136 (a : ℝ) : atom a 26136 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))) := by
  rw [show (26136:ℕ) = 2*13068 by decide, atomMul,decomp13068]
private theorem decomp27104 (a : ℝ) : atom a 27104 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (27104:ℕ) = 2*13552 by decide, atomMul,decomp13552]
private theorem decomp27225 (a : ℝ) : atom a 27225 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))) := by
  rw [show (27225:ℕ) = 3*9075 by decide, atomMul,decomp9075]
private theorem decomp29040 (a : ℝ) : atom a 29040 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (29040:ℕ) = 2*14520 by decide, atomMul,decomp14520]
private theorem decomp29403 (a : ℝ) : atom a 29403 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))) := by
  rw [show (29403:ℕ) = 3*9801 by decide, atomMul,decomp9801]
private theorem decomp29645 (a : ℝ) : atom a 29645 = atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))) := by
  rw [show (29645:ℕ) = 5*5929 by decide, atomMul,decomp5929]
private theorem decomp15125 (a : ℝ) : atom a 15125 = atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))) := by
  rw [show (15125:ℕ) = 5*3025 by decide, atomMul,decomp3025]
private theorem decomp30250 (a : ℝ) : atom a 30250 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))) := by
  rw [show (30250:ℕ) = 2*15125 by decide, atomMul,decomp15125]
private theorem decomp30492 (a : ℝ) : atom a 30492 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (30492:ℕ) = 2*15246 by decide, atomMul,decomp15246]
private theorem decomp30976 (a : ℝ) : atom a 30976 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (30976:ℕ) = 2*15488 by decide, atomMul,decomp15488]
private theorem decomp32670 (a : ℝ) : atom a 32670 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (32670:ℕ) = 2*16335 by decide, atomMul,decomp16335]
private theorem decomp33880 (a : ℝ) : atom a 33880 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (33880:ℕ) = 2*16940 by decide, atomMul,decomp16940]
private theorem decomp34848 (a : ℝ) : atom a 34848 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (34848:ℕ) = 2*17424 by decide, atomMul,decomp17424]
private theorem decomp35574 (a : ℝ) : atom a 35574 = atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (35574:ℕ) = 2*17787 by decide, atomMul,decomp17787]
private theorem decomp36300 (a : ℝ) : atom a 36300 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (36300:ℕ) = 2*18150 by decide, atomMul,decomp18150]
private theorem decomp38115 (a : ℝ) : atom a 38115 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (38115:ℕ) = 3*12705 by decide, atomMul,decomp12705]
private theorem decomp38720 (a : ℝ) : atom a 38720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (38720:ℕ) = 2*19360 by decide, atomMul,decomp19360]
private theorem decomp39204 (a : ℝ) : atom a 39204 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))) := by
  rw [show (39204:ℕ) = 2*19602 by decide, atomMul,decomp19602]
private theorem decomp40656 (a : ℝ) : atom a 40656 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (40656:ℕ) = 2*20328 by decide, atomMul,decomp20328]
private theorem decomp42350 (a : ℝ) : atom a 42350 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (42350:ℕ) = 2*21175 by decide, atomMul,decomp21175]
private theorem decomp43560 (a : ℝ) : atom a 43560 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (43560:ℕ) = 2*21780 by decide, atomMul,decomp21780]
private theorem decomp45738 (a : ℝ) : atom a 45738 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (45738:ℕ) = 2*22869 by decide, atomMul,decomp22869]
private theorem decomp46464 (a : ℝ) : atom a 46464 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (46464:ℕ) = 2*23232 by decide, atomMul,decomp23232]
private theorem decomp47432 (a : ℝ) : atom a 47432 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (47432:ℕ) = 2*23716 by decide, atomMul,decomp23716]
private theorem decomp48400 (a : ℝ) : atom a 48400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (48400:ℕ) = 2*24200 by decide, atomMul,decomp24200]
private theorem decomp49005 (a : ℝ) : atom a 49005 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (49005:ℕ) = 3*16335 by decide, atomMul,decomp16335]
private theorem decomp50820 (a : ℝ) : atom a 50820 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (50820:ℕ) = 2*25410 by decide, atomMul,decomp25410]
private theorem decomp52272 (a : ℝ) : atom a 52272 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (52272:ℕ) = 2*26136 by decide, atomMul,decomp26136]
private theorem decomp53361 (a : ℝ) : atom a 53361 = atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (53361:ℕ) = 3*17787 by decide, atomMul,decomp17787]
private theorem decomp54208 (a : ℝ) : atom a 54208 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (54208:ℕ) = 2*27104 by decide, atomMul,decomp27104]
private theorem decomp54450 (a : ℝ) : atom a 54450 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (54450:ℕ) = 2*27225 by decide, atomMul,decomp27225]
private theorem decomp58080 (a : ℝ) : atom a 58080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (58080:ℕ) = 2*29040 by decide, atomMul,decomp29040]
private theorem decomp58806 (a : ℝ) : atom a 58806 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))) := by
  rw [show (58806:ℕ) = 2*29403 by decide, atomMul,decomp29403]
private theorem decomp59290 (a : ℝ) : atom a 59290 = atom a 2 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (59290:ℕ) = 2*29645 by decide, atomMul,decomp29645]
private theorem decomp60500 (a : ℝ) : atom a 60500 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (60500:ℕ) = 2*30250 by decide, atomMul,decomp30250]
private theorem decomp60984 (a : ℝ) : atom a 60984 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (60984:ℕ) = 2*30492 by decide, atomMul,decomp30492]
private theorem decomp63525 (a : ℝ) : atom a 63525 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (63525:ℕ) = 3*21175 by decide, atomMul,decomp21175]
private theorem decomp65340 (a : ℝ) : atom a 65340 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (65340:ℕ) = 2*32670 by decide, atomMul,decomp32670]
private theorem decomp67760 (a : ℝ) : atom a 67760 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (67760:ℕ) = 2*33880 by decide, atomMul,decomp33880]
private theorem decomp68607 (a : ℝ) : atom a 68607 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (68607:ℕ) = 3*22869 by decide, atomMul,decomp22869]
private theorem decomp69696 (a : ℝ) : atom a 69696 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (69696:ℕ) = 2*34848 by decide, atomMul,decomp34848]
private theorem decomp71148 (a : ℝ) : atom a 71148 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (71148:ℕ) = 2*35574 by decide, atomMul,decomp35574]
private theorem decomp72600 (a : ℝ) : atom a 72600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (72600:ℕ) = 2*36300 by decide, atomMul,decomp36300]
private theorem decomp76230 (a : ℝ) : atom a 76230 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (76230:ℕ) = 2*38115 by decide, atomMul,decomp38115]
private theorem decomp77440 (a : ℝ) : atom a 77440 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (77440:ℕ) = 2*38720 by decide, atomMul,decomp38720]
private theorem decomp78408 (a : ℝ) : atom a 78408 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (78408:ℕ) = 2*39204 by decide, atomMul,decomp39204]
private theorem decomp81312 (a : ℝ) : atom a 81312 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (81312:ℕ) = 2*40656 by decide, atomMul,decomp40656]
private theorem decomp81675 (a : ℝ) : atom a 81675 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (81675:ℕ) = 3*27225 by decide, atomMul,decomp27225]
private theorem decomp84700 (a : ℝ) : atom a 84700 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (84700:ℕ) = 2*42350 by decide, atomMul,decomp42350]
private theorem decomp87120 (a : ℝ) : atom a 87120 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (87120:ℕ) = 2*43560 by decide, atomMul,decomp43560]
private theorem decomp88935 (a : ℝ) : atom a 88935 = atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (88935:ℕ) = 3*29645 by decide, atomMul,decomp29645]
private theorem decomp45375 (a : ℝ) : atom a 45375 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))) := by
  rw [show (45375:ℕ) = 3*15125 by decide, atomMul,decomp15125]
private theorem decomp90750 (a : ℝ) : atom a 90750 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (90750:ℕ) = 2*45375 by decide, atomMul,decomp45375]
private theorem decomp91476 (a : ℝ) : atom a 91476 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (91476:ℕ) = 2*45738 by decide, atomMul,decomp45738]
private theorem decomp92928 (a : ℝ) : atom a 92928 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (92928:ℕ) = 2*46464 by decide, atomMul,decomp46464]
private theorem decomp94864 (a : ℝ) : atom a 94864 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (94864:ℕ) = 2*47432 by decide, atomMul,decomp47432]
private theorem decomp96800 (a : ℝ) : atom a 96800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (96800:ℕ) = 2*48400 by decide, atomMul,decomp48400]
private theorem decomp98010 (a : ℝ) : atom a 98010 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (98010:ℕ) = 2*49005 by decide, atomMul,decomp49005]
private theorem decomp101640 (a : ℝ) : atom a 101640 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (101640:ℕ) = 2*50820 by decide, atomMul,decomp50820]
private theorem decomp104544 (a : ℝ) : atom a 104544 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (104544:ℕ) = 2*52272 by decide, atomMul,decomp52272]
private theorem decomp106722 (a : ℝ) : atom a 106722 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (106722:ℕ) = 2*53361 by decide, atomMul,decomp53361]
private theorem decomp108416 (a : ℝ) : atom a 108416 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (108416:ℕ) = 2*54208 by decide, atomMul,decomp54208]
private theorem decomp108900 (a : ℝ) : atom a 108900 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (108900:ℕ) = 2*54450 by decide, atomMul,decomp54450]
private theorem decomp114345 (a : ℝ) : atom a 114345 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (114345:ℕ) = 3*38115 by decide, atomMul,decomp38115]
private theorem decomp116160 (a : ℝ) : atom a 116160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (116160:ℕ) = 2*58080 by decide, atomMul,decomp58080]
private theorem decomp117612 (a : ℝ) : atom a 117612 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (117612:ℕ) = 2*58806 by decide, atomMul,decomp58806]
private theorem decomp118580 (a : ℝ) : atom a 118580 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (118580:ℕ) = 2*59290 by decide, atomMul,decomp59290]
private theorem decomp121000 (a : ℝ) : atom a 121000 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (121000:ℕ) = 2*60500 by decide, atomMul,decomp60500]
private theorem decomp121968 (a : ℝ) : atom a 121968 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (121968:ℕ) = 2*60984 by decide, atomMul,decomp60984]
private theorem decomp127050 (a : ℝ) : atom a 127050 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (127050:ℕ) = 2*63525 by decide, atomMul,decomp63525]
private theorem decomp130680 (a : ℝ) : atom a 130680 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (130680:ℕ) = 2*65340 by decide, atomMul,decomp65340]
private theorem decomp135520 (a : ℝ) : atom a 135520 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (135520:ℕ) = 2*67760 by decide, atomMul,decomp67760]
private theorem decomp137214 (a : ℝ) : atom a 137214 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (137214:ℕ) = 2*68607 by decide, atomMul,decomp68607]
private theorem decomp139392 (a : ℝ) : atom a 139392 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (139392:ℕ) = 2*69696 by decide, atomMul,decomp69696]
private theorem decomp142296 (a : ℝ) : atom a 142296 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (142296:ℕ) = 2*71148 by decide, atomMul,decomp71148]
private theorem decomp145200 (a : ℝ) : atom a 145200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (145200:ℕ) = 2*72600 by decide, atomMul,decomp72600]
private theorem decomp147015 (a : ℝ) : atom a 147015 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (147015:ℕ) = 3*49005 by decide, atomMul,decomp49005]
private theorem decomp148225 (a : ℝ) : atom a 148225 = atom a 5 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (148225:ℕ) = 5*29645 by decide, atomMul,decomp29645]
private theorem decomp152460 (a : ℝ) : atom a 152460 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (152460:ℕ) = 2*76230 by decide, atomMul,decomp76230]
private theorem decomp154880 (a : ℝ) : atom a 154880 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (154880:ℕ) = 2*77440 by decide, atomMul,decomp77440]
private theorem decomp156816 (a : ℝ) : atom a 156816 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (156816:ℕ) = 2*78408 by decide, atomMul,decomp78408]
private theorem decomp160083 (a : ℝ) : atom a 160083 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (160083:ℕ) = 3*53361 by decide, atomMul,decomp53361]
private theorem decomp162624 (a : ℝ) : atom a 162624 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (162624:ℕ) = 2*81312 by decide, atomMul,decomp81312]
private theorem decomp163350 (a : ℝ) : atom a 163350 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (163350:ℕ) = 2*81675 by decide, atomMul,decomp81675]
private theorem decomp169400 (a : ℝ) : atom a 169400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (169400:ℕ) = 2*84700 by decide, atomMul,decomp84700]
private theorem decomp174240 (a : ℝ) : atom a 174240 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (174240:ℕ) = 2*87120 by decide, atomMul,decomp87120]
private theorem decomp177870 (a : ℝ) : atom a 177870 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (177870:ℕ) = 2*88935 by decide, atomMul,decomp88935]
private theorem decomp181500 (a : ℝ) : atom a 181500 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (181500:ℕ) = 2*90750 by decide, atomMul,decomp90750]
private theorem decomp182952 (a : ℝ) : atom a 182952 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (182952:ℕ) = 2*91476 by decide, atomMul,decomp91476]
private theorem decomp189728 (a : ℝ) : atom a 189728 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (189728:ℕ) = 2*94864 by decide, atomMul,decomp94864]
private theorem decomp190575 (a : ℝ) : atom a 190575 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (190575:ℕ) = 3*63525 by decide, atomMul,decomp63525]
private theorem decomp193600 (a : ℝ) : atom a 193600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (193600:ℕ) = 2*96800 by decide, atomMul,decomp96800]
private theorem decomp196020 (a : ℝ) : atom a 196020 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (196020:ℕ) = 2*98010 by decide, atomMul,decomp98010]
private theorem decomp203280 (a : ℝ) : atom a 203280 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (203280:ℕ) = 2*101640 by decide, atomMul,decomp101640]
private theorem decomp205821 (a : ℝ) : atom a 205821 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (205821:ℕ) = 3*68607 by decide, atomMul,decomp68607]
private theorem decomp209088 (a : ℝ) : atom a 209088 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (209088:ℕ) = 2*104544 by decide, atomMul,decomp104544]
private theorem decomp105875 (a : ℝ) : atom a 105875 = atom a 5 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))) := by
  rw [show (105875:ℕ) = 5*21175 by decide, atomMul,decomp21175]
private theorem decomp211750 (a : ℝ) : atom a 211750 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (211750:ℕ) = 2*105875 by decide, atomMul,decomp105875]
private theorem decomp213444 (a : ℝ) : atom a 213444 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (213444:ℕ) = 2*106722 by decide, atomMul,decomp106722]
private theorem decomp216832 (a : ℝ) : atom a 216832 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (216832:ℕ) = 2*108416 by decide, atomMul,decomp108416]
private theorem decomp217800 (a : ℝ) : atom a 217800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (217800:ℕ) = 2*108900 by decide, atomMul,decomp108900]
private theorem decomp228690 (a : ℝ) : atom a 228690 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (228690:ℕ) = 2*114345 by decide, atomMul,decomp114345]
private theorem decomp232320 (a : ℝ) : atom a 232320 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (232320:ℕ) = 2*116160 by decide, atomMul,decomp116160]
private theorem decomp235224 (a : ℝ) : atom a 235224 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (235224:ℕ) = 2*117612 by decide, atomMul,decomp117612]
private theorem decomp237160 (a : ℝ) : atom a 237160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (237160:ℕ) = 2*118580 by decide, atomMul,decomp118580]
private theorem decomp242000 (a : ℝ) : atom a 242000 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (242000:ℕ) = 2*121000 by decide, atomMul,decomp121000]
private theorem decomp243936 (a : ℝ) : atom a 243936 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (243936:ℕ) = 2*121968 by decide, atomMul,decomp121968]
private theorem decomp245025 (a : ℝ) : atom a 245025 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (245025:ℕ) = 3*81675 by decide, atomMul,decomp81675]
private theorem decomp254100 (a : ℝ) : atom a 254100 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (254100:ℕ) = 2*127050 by decide, atomMul,decomp127050]
private theorem decomp261360 (a : ℝ) : atom a 261360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (261360:ℕ) = 2*130680 by decide, atomMul,decomp130680]
private theorem decomp266805 (a : ℝ) : atom a 266805 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (266805:ℕ) = 3*88935 by decide, atomMul,decomp88935]
private theorem decomp271040 (a : ℝ) : atom a 271040 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (271040:ℕ) = 2*135520 by decide, atomMul,decomp135520]
private theorem decomp136125 (a : ℝ) : atom a 136125 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))) := by
  rw [show (136125:ℕ) = 3*45375 by decide, atomMul,decomp45375]
private theorem decomp272250 (a : ℝ) : atom a 272250 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))) := by
  rw [show (272250:ℕ) = 2*136125 by decide, atomMul,decomp136125]
private theorem decomp274428 (a : ℝ) : atom a 274428 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (274428:ℕ) = 2*137214 by decide, atomMul,decomp137214]
private theorem decomp278784 (a : ℝ) : atom a 278784 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))))))) := by
  rw [show (278784:ℕ) = 2*139392 by decide, atomMul,decomp139392]
private theorem decomp284592 (a : ℝ) : atom a 284592 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (284592:ℕ) = 2*142296 by decide, atomMul,decomp142296]
private theorem decomp290400 (a : ℝ) : atom a 290400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (290400:ℕ) = 2*145200 by decide, atomMul,decomp145200]
private theorem decomp294030 (a : ℝ) : atom a 294030 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (294030:ℕ) = 2*147015 by decide, atomMul,decomp147015]
private theorem decomp296450 (a : ℝ) : atom a 296450 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))) := by
  rw [show (296450:ℕ) = 2*148225 by decide, atomMul,decomp148225]
private theorem decomp304920 (a : ℝ) : atom a 304920 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (304920:ℕ) = 2*152460 by decide, atomMul,decomp152460]
private theorem decomp313632 (a : ℝ) : atom a 313632 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (313632:ℕ) = 2*156816 by decide, atomMul,decomp156816]
private theorem decomp320166 (a : ℝ) : atom a 320166 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (320166:ℕ) = 2*160083 by decide, atomMul,decomp160083]
private theorem decomp325248 (a : ℝ) : atom a 325248 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (325248:ℕ) = 2*162624 by decide, atomMul,decomp162624]
private theorem decomp326700 (a : ℝ) : atom a 326700 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (326700:ℕ) = 2*163350 by decide, atomMul,decomp163350]
private theorem decomp338800 (a : ℝ) : atom a 338800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (338800:ℕ) = 2*169400 by decide, atomMul,decomp169400]
private theorem decomp343035 (a : ℝ) : atom a 343035 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (343035:ℕ) = 3*114345 by decide, atomMul,decomp114345]
private theorem decomp348480 (a : ℝ) : atom a 348480 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (348480:ℕ) = 2*174240 by decide, atomMul,decomp174240]
private theorem decomp355740 (a : ℝ) : atom a 355740 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (355740:ℕ) = 2*177870 by decide, atomMul,decomp177870]
private theorem decomp365904 (a : ℝ) : atom a 365904 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (365904:ℕ) = 2*182952 by decide, atomMul,decomp182952]
private theorem decomp379456 (a : ℝ) : atom a 379456 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (379456:ℕ) = 2*189728 by decide, atomMul,decomp189728]
private theorem decomp381150 (a : ℝ) : atom a 381150 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (381150:ℕ) = 2*190575 by decide, atomMul,decomp190575]
private theorem decomp387200 (a : ℝ) : atom a 387200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (387200:ℕ) = 2*193600 by decide, atomMul,decomp193600]
private theorem decomp392040 (a : ℝ) : atom a 392040 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (392040:ℕ) = 2*196020 by decide, atomMul,decomp196020]
private theorem decomp406560 (a : ℝ) : atom a 406560 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (406560:ℕ) = 2*203280 by decide, atomMul,decomp203280]
private theorem decomp411642 (a : ℝ) : atom a 411642 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (411642:ℕ) = 2*205821 by decide, atomMul,decomp205821]
private theorem decomp418176 (a : ℝ) : atom a 418176 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))))))) := by
  rw [show (418176:ℕ) = 2*209088 by decide, atomMul,decomp209088]
private theorem decomp423500 (a : ℝ) : atom a 423500 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (423500:ℕ) = 2*211750 by decide, atomMul,decomp211750]
private theorem decomp426888 (a : ℝ) : atom a 426888 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (426888:ℕ) = 2*213444 by decide, atomMul,decomp213444]
private theorem decomp435600 (a : ℝ) : atom a 435600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (435600:ℕ) = 2*217800 by decide, atomMul,decomp217800]
private theorem decomp457380 (a : ℝ) : atom a 457380 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (457380:ℕ) = 2*228690 by decide, atomMul,decomp228690]
private theorem decomp470448 (a : ℝ) : atom a 470448 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (470448:ℕ) = 2*235224 by decide, atomMul,decomp235224]
private theorem decomp474320 (a : ℝ) : atom a 474320 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (474320:ℕ) = 2*237160 by decide, atomMul,decomp237160]
private theorem decomp480249 (a : ℝ) : atom a 480249 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (480249:ℕ) = 3*160083 by decide, atomMul,decomp160083]
private theorem decomp487872 (a : ℝ) : atom a 487872 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (487872:ℕ) = 2*243936 by decide, atomMul,decomp243936]
private theorem decomp490050 (a : ℝ) : atom a 490050 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (490050:ℕ) = 2*245025 by decide, atomMul,decomp245025]
private theorem decomp508200 (a : ℝ) : atom a 508200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (508200:ℕ) = 2*254100 by decide, atomMul,decomp254100]
private theorem decomp522720 (a : ℝ) : atom a 522720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (522720:ℕ) = 2*261360 by decide, atomMul,decomp261360]
private theorem decomp533610 (a : ℝ) : atom a 533610 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (533610:ℕ) = 2*266805 by decide, atomMul,decomp266805]
private theorem decomp542080 (a : ℝ) : atom a 542080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (542080:ℕ) = 2*271040 by decide, atomMul,decomp271040]
private theorem decomp544500 (a : ℝ) : atom a 544500 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (544500:ℕ) = 2*272250 by decide, atomMul,decomp272250]
private theorem decomp548856 (a : ℝ) : atom a 548856 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (548856:ℕ) = 2*274428 by decide, atomMul,decomp274428]
private theorem decomp588060 (a : ℝ) : atom a 588060 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (588060:ℕ) = 2*294030 by decide, atomMul,decomp294030]
private theorem decomp592900 (a : ℝ) : atom a 592900 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 11))))))) := by
  rw [show (592900:ℕ) = 2*296450 by decide, atomMul,decomp296450]
private theorem decomp609840 (a : ℝ) : atom a 609840 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (609840:ℕ) = 2*304920 by decide, atomMul,decomp304920]
private theorem decomp627264 (a : ℝ) : atom a 627264 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11))))))))))) := by
  rw [show (627264:ℕ) = 2*313632 by decide, atomMul,decomp313632]
private theorem decomp653400 (a : ℝ) : atom a 653400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (653400:ℕ) = 2*326700 by decide, atomMul,decomp326700]
private theorem decomp677600 (a : ℝ) : atom a 677600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (677600:ℕ) = 2*338800 by decide, atomMul,decomp338800]
private theorem decomp686070 (a : ℝ) : atom a 686070 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (686070:ℕ) = 2*343035 by decide, atomMul,decomp343035]
private theorem decomp696960 (a : ℝ) : atom a 696960 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11))))))))))) := by
  rw [show (696960:ℕ) = 2*348480 by decide, atomMul,decomp348480]
private theorem decomp762300 (a : ℝ) : atom a 762300 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11)))))))) := by
  rw [show (762300:ℕ) = 2*381150 by decide, atomMul,decomp381150]
private theorem decomp784080 (a : ℝ) : atom a 784080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (784080:ℕ) = 2*392040 by decide, atomMul,decomp392040]
private theorem decomp871200 (a : ℝ) : atom a 871200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11)))))))))) := by
  rw [show (871200:ℕ) = 2*435600 by decide, atomMul,decomp435600]
private theorem decomp980100 (a : ℝ) : atom a 980100 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11))))))))) := by
  rw [show (980100:ℕ) = 2*490050 by decide, atomMul,decomp490050]
theorem identity (a : ℝ) :
    90*obs 10 a - old 10 a*inc 10 a = 4*(total a rows) := by
  simp only [obs,old,inc,Study03.total,Study03.off,Fin.sum_univ_succ]
  norm_num [kernel,aaDen]
  simp only [rows,total,decomp4, decomp6, decomp8, decomp9, decomp10, decomp12, decomp14, decomp15, decomp18, decomp20, decomp21, decomp22, decomp24, decomp28, decomp30, decomp33, decomp35, decomp36, decomp40, decomp42, decomp44, decomp45, decomp55, decomp56, decomp63, decomp66, decomp70, decomp72, decomp77, decomp88, decomp90, decomp99, decomp110, decomp484, decomp726, decomp968, decomp1089, decomp1210, decomp1452, decomp1694, decomp1815, decomp1936, decomp2178, decomp2420, decomp2541, decomp2904, decomp3025, decomp3267, decomp3388, decomp3630, decomp3872, decomp4235, decomp4356, decomp4840, decomp5082, decomp5445, decomp5808, decomp5929, decomp6050, decomp6534, decomp6776, decomp7260, decomp7623, decomp7744, decomp8470, decomp8712, decomp9075, decomp9680, decomp9801, decomp10164, decomp10890, decomp11616, decomp11858, decomp12100, decomp12705, decomp13068, decomp13552, decomp14520, decomp15246, decomp15488, decomp16335, decomp16940, decomp17424, decomp17787, decomp18150, decomp19360, decomp19602, decomp20328, decomp21175, decomp21780, decomp22869, decomp23232, decomp23716, decomp24200, decomp25410, decomp26136, decomp27104, decomp27225, decomp29040, decomp29403, decomp29645, decomp30250, decomp30492, decomp30976, decomp32670, decomp33880, decomp34848, decomp35574, decomp36300, decomp38115, decomp38720, decomp39204, decomp40656, decomp42350, decomp43560, decomp45738, decomp46464, decomp47432, decomp48400, decomp49005, decomp50820, decomp52272, decomp53361, decomp54208, decomp54450, decomp58080, decomp58806, decomp59290, decomp60500, decomp60984, decomp63525, decomp65340, decomp67760, decomp68607, decomp69696, decomp71148, decomp72600, decomp76230, decomp77440, decomp78408, decomp81312, decomp81675, decomp84700, decomp87120, decomp88935, decomp90750, decomp91476, decomp92928, decomp94864, decomp96800, decomp98010, decomp101640, decomp104544, decomp106722, decomp108416, decomp108900, decomp114345, decomp116160, decomp117612, decomp118580, decomp121000, decomp121968, decomp127050, decomp130680, decomp135520, decomp137214, decomp139392, decomp142296, decomp145200, decomp147015, decomp148225, decomp152460, decomp154880, decomp156816, decomp160083, decomp162624, decomp163350, decomp169400, decomp174240, decomp177870, decomp181500, decomp182952, decomp189728, decomp190575, decomp193600, decomp196020, decomp203280, decomp205821, decomp209088, decomp211750, decomp213444, decomp216832, decomp217800, decomp228690, decomp232320, decomp235224, decomp237160, decomp242000, decomp243936, decomp245025, decomp254100, decomp261360, decomp266805, decomp271040, decomp272250, decomp274428, decomp278784, decomp284592, decomp290400, decomp294030, decomp296450, decomp304920, decomp313632, decomp320166, decomp325248, decomp326700, decomp338800, decomp343035, decomp348480, decomp355740, decomp365904, decomp379456, decomp381150, decomp387200, decomp392040, decomp406560, decomp411642, decomp418176, decomp423500, decomp426888, decomp435600, decomp457380, decomp470448, decomp474320, decomp480249, decomp487872, decomp490050, decomp508200, decomp522720, decomp533610, decomp542080, decomp544500, decomp548856, decomp588060, decomp592900, decomp609840, decomp627264, decomp653400, decomp677600, decomp686070, decomp696960, decomp762300, decomp784080, decomp871200, decomp980100]
  push_cast
  ring
theorem score11 {a : ℝ} (ha : 0 < a) : 1 < nScore a 11 := by
  have ht := certified test ha
  rw [above (by decide : 4 ≤ 11) a]
  norm_num
  linarith only [identity a, ht]
#print axioms score11
end Direct11
