import AYScore
noncomputable section
namespace Direct13
open Seven Pairing.Work.Growth Finset Real
open Pairing.Board (nScore)
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
def rows : List Row := [
  (676,60,0),
  (1014,0,10),
  (1352,0,9),
  (1521,62,0),
  (1690,0,8),
  (2028,0,25),
  (2366,0,7),
  (2535,0,6),
  (2704,116,0),
  (3042,0,21),
  (3380,0,20),
  (3549,0,5),
  (3718,0,7),
  (4056,0,43),
  (4225,64,0),
  (4563,0,5),
  (4732,0,11),
  (5070,0,29),
  (5408,0,13),
  (5577,0,5),
  (5915,0,3),
  (6084,219,0),
  (6760,0,28),
  (7098,0,20),
  (7436,0,11),
  (7605,0,9),
  (8112,0,50),
  (8281,65,0),
  (8450,0,7),
  (9126,0,23),
  (9295,0,3),
  (9464,0,14),
  (10140,0,58),
  (10647,0,7),
  (10816,187,0),
  (11154,0,20),
  (11830,0,15),
  (12168,0,62),
  (12675,0,4),
  (13013,0,2),
  (13520,0,31),
  (13689,127,0),
  (14196,0,31),
  (14872,0,14),
  (15210,0,38),
  (16224,0,43),
  (16562,0,2),
  (16731,0,7),
  (16900,246,0),
  (17745,0,11),
  (18252,0,39),
  (18590,0,15),
  (18928,0,15),
  (20280,0,76),
  (20449,65,0),
  (21294,0,25),
  (21632,0,4),
  (22308,0,31),
  (22815,0,10),
  (23660,0,23),
  (24336,397,0),
  (24843,0,2),
  (25350,0,18),
  (26026,0,11),
  (27040,0,24),
  (27378,0,13),
  (27885,0,11),
  (28392,0,38),
  (29575,0,3),
  (29744,0,15),
  (30420,0,65),
  (31941,0,8),
  (32448,0,27),
  (33124,63,0),
  (33462,0,25),
  (33800,0,18),
  (35490,0,29),
  (36504,0,48),
  (37180,0,23),
  (37856,0,9),
  (38025,61,0),
  (39039,0,9),
  (40560,0,70),
  (40898,0,2),
  (41067,0,1),
  (41405,0,2),
  (42250,0,2),
  (42588,0,32),
  (43264,0,1),
  (44616,0,38),
  (45630,0,28),
  (46475,0,3),
  (47320,0,22),
  (48672,0,44),
  (49686,0,4),
  (50193,0,8),
  (50700,0,29),
  (52052,0,10),
  (53235,0,10),
  (54080,0,12),
  (54756,113,0),
  (55770,0,29),
  (56784,0,29),
  (59150,0,9),
  (59488,0,9),
  (60840,0,71),
  (61347,0,2),
  (63882,0,15),
  (64896,0,10),
  (65065,0,7),
  (66248,0,4),
  (66924,0,32),
  (67600,117,0),
  (68445,0,4),
  (70980,0,38),
  (73008,0,36),
  (74360,0,22),
  (74529,63,0),
  (75712,0,5),
  (76050,0,16),
  (78078,0,16),
  (81120,0,45),
  (81796,63,0),
  (82134,0,2),
  (82810,0,4),
  (83655,0,10),
  (84500,0,3),
  (85176,0,33),
  (88725,0,3),
  (89232,0,29),
  (91091,0,2),
  (91260,0,38),
  (92950,0,9),
  (94640,0,17),
  (95823,0,3),
  (97344,175,0),
  (99372,0,6),
  (100386,0,15),
  (101400,0,29),
  (102245,0,2),
  (104104,0,11),
  (106470,0,22),
  (108160,0,4),
  (109512,0,18),
  (111540,0,38),
  (113568,0,19),
  (114075,0,3),
  (117117,0,8),
  (118300,0,10),
  (118976,0,5),
  (121680,0,55),
  (122694,0,4),
  (124215,0,2),
  (126750,0,2),
  (127764,0,18),
  (129792,0,2),
  (130130,0,13),
  (132496,63,0),
  (133848,0,33),
  (135200,0,9),
  (136890,0,10),
  (139425,0,3),
  (141960,0,35),
  (143143,0,2),
  (146016,0,20),
  (148720,0,17),
  (149058,0,4),
  (150579,0,3),
  (151424,0,2),
  (152100,177,0),
  (156156,0,19),
  (159705,0,6),
  (162240,0,21),
  (163592,0,4),
  (164268,0,3),
  (165620,0,4),
  (167310,0,22),
  (169000,0,2),
  (170352,0,23),
  (177450,0,9),
  (178464,0,19),
  (182182,0,2),
  (182520,0,35),
  (184041,63,0),
  (185900,0,10),
  (189280,0,10),
  (191646,0,5),
  (194688,0,8),
  (195195,0,7),
  (198744,0,6),
  (200772,0,18),
  (202800,0,20),
  (204490,0,4),
  (205335,0,1),
  (207025,65,0),
  (208208,0,7),
  (212940,0,25),
  (216320,0,1),
  (219024,121,0),
  (223080,0,35),
  (223587,0,2),
  (227136,0,9),
  (228150,0,8),
  (234234,0,11),
  (236600,0,8),
  (237952,0,2),
  (243360,0,30),
  (245388,0,6),
  (248430,0,4),
  (250965,0,6),
  (253500,0,3),
  (255528,0,16),
  (260260,0,12),
  (264992,0,2),
  (266175,0,2),
  (267696,0,23),
  (270400,128,0),
  (273273,0,2),
  (273780,0,12),
  (278850,0,9),
  (283920,0,23),
  (286286,0,2),
  (287469,0,1),
  (292032,0,8),
  (295750,0,1),
  (297440,0,10),
  (298116,61,0),
  (301158,0,5),
  (302848,0,1),
  (304200,0,18),
  (306735,0,2),
  (312312,0,16),
  (319410,0,11),
  (324480,0,6),
  (325325,0,2),
  (327184,63,0),
  (328536,0,3),
  (331240,0,4),
  (334620,0,25),
  (338000,0,1),
  (340704,0,14),
  (342225,65,0),
  (351351,0,5),
  (354900,0,9),
  (356928,0,9),
  (364364,0,2),
  (365040,0,22),
  (368082,0,4),
  (371800,0,8),
  (372645,0,2),
  (378560,0,5),
  (380250,0,1),
  (383292,0,6),
  (389376,0,2),
  (390390,0,13),
  (397488,0,4),
  (401544,0,16),
  (405600,0,9),
  (408980,0,4),
  (410670,0,2),
  (414050,0,2),
  (416416,0,5),
  (418275,0,2),
  (425880,0,22),
  (429429,0,2),
  (438048,0,5),
  (446160,0,23),
  (447174,0,2),
  (451737,0,1),
  (454272,0,4),
  (455455,0,2),
  (456300,0,8),
  (464750,0,1),
  (468468,0,13),
  (473200,0,5),
  (475904,0,1),
  (479115,0,2),
  (486720,0,12),
  (490776,0,6),
  (496860,0,4),
  (501930,0,11),
  (507000,0,1),
  (511056,0,10),
  (511225,65,0),
  (520520,0,11),
  (529984,65,0),
  (532350,0,5),
  (535392,0,14),
  (540800,0,1),
  (546546,0,2),
  (547560,0,10),
  (552123,0,2),
  (557700,0,9),
  (567840,0,11),
  (572572,0,2),
  (574938,0,1),
  (584064,0,3),
  (585585,0,6),
  (591500,0,1),
  (594880,0,5),
  (596232,0,4),
  (602316,0,6),
  (608400,122,0),
  (613470,0,4),
  (624624,0,10),
  (638820,0,9),
  (648960,0,1),
  (650650,0,5),
  (654368,0,2),
  (657072,0,2),
  (662480,0,2),
  (669240,0,22),
  (670761,65,0),
  (681408,0,6),
  (684450,0,2),
  (702702,0,5),
  (709800,0,5),
  (713856,0,4),
  (715715,0,2),
  (728728,0,2),
  (730080,0,9),
  (736164,61,0),
  (743600,0,5),
  (745290,0,2),
  (752895,0,2),
  (757120,0,1),
  (760500,0,1),
  (766584,0,5),
  (780780,0,11),
  (794976,0,2),
  (803088,0,10),
  (811200,0,2),
  (817960,0,4),
  (819819,0,2),
  (821340,0,2),
  (828100,65,0),
  (832832,0,2),
  (836550,0,5),
  (851760,0,10),
  (858858,0,2),
  (876096,64,0),
  (892320,0,11),
  (894348,0,2),
  (903474,0,1),
  (908544,0,1),
  (910910,0,2),
  (912600,0,4),
  (920205,0,2),
  (929500,0,1),
  (936936,0,11),
  (946400,0,1),
  (958230,0,2),
  (973440,0,2),
  (981552,0,4),
  (993720,0,2),
  (1002001,65,0),
  (1003860,0,9),
  (1022112,0,5),
  (1022450,0,2),
  (1041040,0,5),
  (1054053,0,2),
  (1064700,0,2),
  (1070784,0,6),
  (1093092,0,2),
  (1095120,0,4),
  (1104246,0,2),
  (1115400,0,5),
  (1135680,0,3),
  (1145144,0,2),
  (1149876,0,1),
  (1168128,0,1),
  (1171170,0,6),
  (1189760,0,1),
  (1192464,65,0),
  (1204632,0,5),
  (1216800,0,2),
  (1226940,0,4),
  (1249248,0,5),
  (1277640,0,4),
  (1288287,0,2),
  (1301300,0,2),
  (1308736,65,0),
  (1314144,0,1),
  (1338480,0,10),
  (1362816,0,1),
  (1368900,65,0),
  (1405404,0,5),
  (1419600,0,1),
  (1427712,0,1),
  (1431430,0,2),
  (1460160,0,2),
  (1472328,0,4),
  (1487200,0,1),
  (1505790,0,2),
  (1533168,0,1),
  (1561560,0,5),
  (1606176,0,5),
  (1635920,0,2),
  (1642680,0,1),
  (1656369,65,0),
  (1673100,0,2),
  (1703520,0,1),
  (1717716,0,2),
  (1784640,0,3),
  (1806948,0,1),
  (1825200,0,1),
  (1840410,0,2),
  (1873872,0,2),
  (1963104,0,2),
  (2007720,0,4),
  (2044900,65,0),
  (2141568,0,1),
  (2208492,0,2),
  (2230800,0,1),
  (2409264,0,1),
  (2453880,0,2),
  (2676960,0,1),
  (2944656,65,0)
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
private theorem decomp26 (a : ℝ) : atom a 26 = atom a 2 * (atom a 13) := by
  rw [show (26:ℕ) = 2*13 by decide, atomMul]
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
private theorem decomp39 (a : ℝ) : atom a 39 = atom a 3 * (atom a 13) := by
  rw [show (39:ℕ) = 3*13 by decide, atomMul]
private theorem decomp40 (a : ℝ) : atom a 40 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5))) := by
  rw [show (40:ℕ) = 2*20 by decide, atomMul,decomp20]
private theorem decomp42 (a : ℝ) : atom a 42 = atom a 2 * (atom a 3 * (atom a 7)) := by
  rw [show (42:ℕ) = 2*21 by decide, atomMul,decomp21]
private theorem decomp44 (a : ℝ) : atom a 44 = atom a 2 * (atom a 2 * (atom a 11)) := by
  rw [show (44:ℕ) = 2*22 by decide, atomMul,decomp22]
private theorem decomp45 (a : ℝ) : atom a 45 = atom a 3 * (atom a 3 * (atom a 5)) := by
  rw [show (45:ℕ) = 3*15 by decide, atomMul,decomp15]
private theorem decomp52 (a : ℝ) : atom a 52 = atom a 2 * (atom a 2 * (atom a 13)) := by
  rw [show (52:ℕ) = 2*26 by decide, atomMul,decomp26]
private theorem decomp55 (a : ℝ) : atom a 55 = atom a 5 * (atom a 11) := by
  rw [show (55:ℕ) = 5*11 by decide, atomMul]
private theorem decomp56 (a : ℝ) : atom a 56 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7))) := by
  rw [show (56:ℕ) = 2*28 by decide, atomMul,decomp28]
private theorem decomp60 (a : ℝ) : atom a 60 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5))) := by
  rw [show (60:ℕ) = 2*30 by decide, atomMul,decomp30]
private theorem decomp63 (a : ℝ) : atom a 63 = atom a 3 * (atom a 3 * (atom a 7)) := by
  rw [show (63:ℕ) = 3*21 by decide, atomMul,decomp21]
private theorem decomp65 (a : ℝ) : atom a 65 = atom a 5 * (atom a 13) := by
  rw [show (65:ℕ) = 5*13 by decide, atomMul]
private theorem decomp66 (a : ℝ) : atom a 66 = atom a 2 * (atom a 3 * (atom a 11)) := by
  rw [show (66:ℕ) = 2*33 by decide, atomMul,decomp33]
private theorem decomp70 (a : ℝ) : atom a 70 = atom a 2 * (atom a 5 * (atom a 7)) := by
  rw [show (70:ℕ) = 2*35 by decide, atomMul,decomp35]
private theorem decomp72 (a : ℝ) : atom a 72 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3)))) := by
  rw [show (72:ℕ) = 2*36 by decide, atomMul,decomp36]
private theorem decomp77 (a : ℝ) : atom a 77 = atom a 7 * (atom a 11) := by
  rw [show (77:ℕ) = 7*11 by decide, atomMul]
private theorem decomp78 (a : ℝ) : atom a 78 = atom a 2 * (atom a 3 * (atom a 13)) := by
  rw [show (78:ℕ) = 2*39 by decide, atomMul,decomp39]
private theorem decomp84 (a : ℝ) : atom a 84 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7))) := by
  rw [show (84:ℕ) = 2*42 by decide, atomMul,decomp42]
private theorem decomp88 (a : ℝ) : atom a 88 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 11))) := by
  rw [show (88:ℕ) = 2*44 by decide, atomMul,decomp44]
private theorem decomp90 (a : ℝ) : atom a 90 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5))) := by
  rw [show (90:ℕ) = 2*45 by decide, atomMul,decomp45]
private theorem decomp91 (a : ℝ) : atom a 91 = atom a 7 * (atom a 13) := by
  rw [show (91:ℕ) = 7*13 by decide, atomMul]
private theorem decomp99 (a : ℝ) : atom a 99 = atom a 3 * (atom a 3 * (atom a 11)) := by
  rw [show (99:ℕ) = 3*33 by decide, atomMul,decomp33]
private theorem decomp104 (a : ℝ) : atom a 104 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 13))) := by
  rw [show (104:ℕ) = 2*52 by decide, atomMul,decomp52]
private theorem decomp110 (a : ℝ) : atom a 110 = atom a 2 * (atom a 5 * (atom a 11)) := by
  rw [show (110:ℕ) = 2*55 by decide, atomMul,decomp55]
private theorem decomp117 (a : ℝ) : atom a 117 = atom a 3 * (atom a 3 * (atom a 13)) := by
  rw [show (117:ℕ) = 3*39 by decide, atomMul,decomp39]
private theorem decomp130 (a : ℝ) : atom a 130 = atom a 2 * (atom a 5 * (atom a 13)) := by
  rw [show (130:ℕ) = 2*65 by decide, atomMul,decomp65]
private theorem decomp132 (a : ℝ) : atom a 132 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 11))) := by
  rw [show (132:ℕ) = 2*66 by decide, atomMul,decomp66]
private theorem decomp143 (a : ℝ) : atom a 143 = atom a 11 * (atom a 13) := by
  rw [show (143:ℕ) = 11*13 by decide, atomMul]
private theorem decomp156 (a : ℝ) : atom a 156 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 13))) := by
  rw [show (156:ℕ) = 2*78 by decide, atomMul,decomp78]
private theorem decomp169 (a : ℝ) : atom a 169 = atom a 13 * (atom a 13) := by
  rw [show (169:ℕ) = 13*13 by decide, atomMul]
private theorem decomp338 (a : ℝ) : atom a 338 = atom a 2 * (atom a 13 * (atom a 13)) := by
  rw [show (338:ℕ) = 2*169 by decide, atomMul,decomp169]
private theorem decomp676 (a : ℝ) : atom a 676 = atom a 2 * (atom a 2 * (atom a 13 * (atom a 13))) := by
  rw [show (676:ℕ) = 2*338 by decide, atomMul,decomp338]
private theorem decomp507 (a : ℝ) : atom a 507 = atom a 3 * (atom a 13 * (atom a 13)) := by
  rw [show (507:ℕ) = 3*169 by decide, atomMul,decomp169]
private theorem decomp1014 (a : ℝ) : atom a 1014 = atom a 2 * (atom a 3 * (atom a 13 * (atom a 13))) := by
  rw [show (1014:ℕ) = 2*507 by decide, atomMul,decomp507]
private theorem decomp1352 (a : ℝ) : atom a 1352 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 13 * (atom a 13)))) := by
  rw [show (1352:ℕ) = 2*676 by decide, atomMul,decomp676]
private theorem decomp1521 (a : ℝ) : atom a 1521 = atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))) := by
  rw [show (1521:ℕ) = 3*507 by decide, atomMul,decomp507]
private theorem decomp845 (a : ℝ) : atom a 845 = atom a 5 * (atom a 13 * (atom a 13)) := by
  rw [show (845:ℕ) = 5*169 by decide, atomMul,decomp169]
private theorem decomp1690 (a : ℝ) : atom a 1690 = atom a 2 * (atom a 5 * (atom a 13 * (atom a 13))) := by
  rw [show (1690:ℕ) = 2*845 by decide, atomMul,decomp845]
private theorem decomp2028 (a : ℝ) : atom a 2028 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 13 * (atom a 13)))) := by
  rw [show (2028:ℕ) = 2*1014 by decide, atomMul,decomp1014]
private theorem decomp1183 (a : ℝ) : atom a 1183 = atom a 7 * (atom a 13 * (atom a 13)) := by
  rw [show (1183:ℕ) = 7*169 by decide, atomMul,decomp169]
private theorem decomp2366 (a : ℝ) : atom a 2366 = atom a 2 * (atom a 7 * (atom a 13 * (atom a 13))) := by
  rw [show (2366:ℕ) = 2*1183 by decide, atomMul,decomp1183]
private theorem decomp2535 (a : ℝ) : atom a 2535 = atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))) := by
  rw [show (2535:ℕ) = 3*845 by decide, atomMul,decomp845]
private theorem decomp2704 (a : ℝ) : atom a 2704 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 13 * (atom a 13))))) := by
  rw [show (2704:ℕ) = 2*1352 by decide, atomMul,decomp1352]
private theorem decomp3042 (a : ℝ) : atom a 3042 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))) := by
  rw [show (3042:ℕ) = 2*1521 by decide, atomMul,decomp1521]
private theorem decomp3380 (a : ℝ) : atom a 3380 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 13 * (atom a 13)))) := by
  rw [show (3380:ℕ) = 2*1690 by decide, atomMul,decomp1690]
private theorem decomp3549 (a : ℝ) : atom a 3549 = atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))) := by
  rw [show (3549:ℕ) = 3*1183 by decide, atomMul,decomp1183]
private theorem decomp1859 (a : ℝ) : atom a 1859 = atom a 11 * (atom a 13 * (atom a 13)) := by
  rw [show (1859:ℕ) = 11*169 by decide, atomMul,decomp169]
private theorem decomp3718 (a : ℝ) : atom a 3718 = atom a 2 * (atom a 11 * (atom a 13 * (atom a 13))) := by
  rw [show (3718:ℕ) = 2*1859 by decide, atomMul,decomp1859]
private theorem decomp4056 (a : ℝ) : atom a 4056 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 13 * (atom a 13))))) := by
  rw [show (4056:ℕ) = 2*2028 by decide, atomMul,decomp2028]
private theorem decomp4225 (a : ℝ) : atom a 4225 = atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))) := by
  rw [show (4225:ℕ) = 5*845 by decide, atomMul,decomp845]
private theorem decomp4563 (a : ℝ) : atom a 4563 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))) := by
  rw [show (4563:ℕ) = 3*1521 by decide, atomMul,decomp1521]
private theorem decomp4732 (a : ℝ) : atom a 4732 = atom a 2 * (atom a 2 * (atom a 7 * (atom a 13 * (atom a 13)))) := by
  rw [show (4732:ℕ) = 2*2366 by decide, atomMul,decomp2366]
private theorem decomp5070 (a : ℝ) : atom a 5070 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))) := by
  rw [show (5070:ℕ) = 2*2535 by decide, atomMul,decomp2535]
private theorem decomp5408 (a : ℝ) : atom a 5408 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 13 * (atom a 13)))))) := by
  rw [show (5408:ℕ) = 2*2704 by decide, atomMul,decomp2704]
private theorem decomp5577 (a : ℝ) : atom a 5577 = atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))) := by
  rw [show (5577:ℕ) = 3*1859 by decide, atomMul,decomp1859]
private theorem decomp5915 (a : ℝ) : atom a 5915 = atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))) := by
  rw [show (5915:ℕ) = 5*1183 by decide, atomMul,decomp1183]
private theorem decomp6084 (a : ℝ) : atom a 6084 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))) := by
  rw [show (6084:ℕ) = 2*3042 by decide, atomMul,decomp3042]
private theorem decomp6760 (a : ℝ) : atom a 6760 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 13 * (atom a 13))))) := by
  rw [show (6760:ℕ) = 2*3380 by decide, atomMul,decomp3380]
private theorem decomp7098 (a : ℝ) : atom a 7098 = atom a 2 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))) := by
  rw [show (7098:ℕ) = 2*3549 by decide, atomMul,decomp3549]
private theorem decomp7436 (a : ℝ) : atom a 7436 = atom a 2 * (atom a 2 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (7436:ℕ) = 2*3718 by decide, atomMul,decomp3718]
private theorem decomp7605 (a : ℝ) : atom a 7605 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))) := by
  rw [show (7605:ℕ) = 3*2535 by decide, atomMul,decomp2535]
private theorem decomp8112 (a : ℝ) : atom a 8112 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 13 * (atom a 13)))))) := by
  rw [show (8112:ℕ) = 2*4056 by decide, atomMul,decomp4056]
private theorem decomp8281 (a : ℝ) : atom a 8281 = atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))) := by
  rw [show (8281:ℕ) = 7*1183 by decide, atomMul,decomp1183]
private theorem decomp8450 (a : ℝ) : atom a 8450 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))) := by
  rw [show (8450:ℕ) = 2*4225 by decide, atomMul,decomp4225]
private theorem decomp9126 (a : ℝ) : atom a 9126 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))) := by
  rw [show (9126:ℕ) = 2*4563 by decide, atomMul,decomp4563]
private theorem decomp9295 (a : ℝ) : atom a 9295 = atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))) := by
  rw [show (9295:ℕ) = 5*1859 by decide, atomMul,decomp1859]
private theorem decomp9464 (a : ℝ) : atom a 9464 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (9464:ℕ) = 2*4732 by decide, atomMul,decomp4732]
private theorem decomp10140 (a : ℝ) : atom a 10140 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))) := by
  rw [show (10140:ℕ) = 2*5070 by decide, atomMul,decomp5070]
private theorem decomp10647 (a : ℝ) : atom a 10647 = atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))) := by
  rw [show (10647:ℕ) = 3*3549 by decide, atomMul,decomp3549]
private theorem decomp10816 (a : ℝ) : atom a 10816 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 13 * (atom a 13))))))) := by
  rw [show (10816:ℕ) = 2*5408 by decide, atomMul,decomp5408]
private theorem decomp11154 (a : ℝ) : atom a 11154 = atom a 2 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (11154:ℕ) = 2*5577 by decide, atomMul,decomp5577]
private theorem decomp11830 (a : ℝ) : atom a 11830 = atom a 2 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))) := by
  rw [show (11830:ℕ) = 2*5915 by decide, atomMul,decomp5915]
private theorem decomp12168 (a : ℝ) : atom a 12168 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))) := by
  rw [show (12168:ℕ) = 2*6084 by decide, atomMul,decomp6084]
private theorem decomp12675 (a : ℝ) : atom a 12675 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))) := by
  rw [show (12675:ℕ) = 3*4225 by decide, atomMul,decomp4225]
private theorem decomp13013 (a : ℝ) : atom a 13013 = atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))) := by
  rw [show (13013:ℕ) = 7*1859 by decide, atomMul,decomp1859]
private theorem decomp13520 (a : ℝ) : atom a 13520 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (13520:ℕ) = 2*6760 by decide, atomMul,decomp6760]
private theorem decomp13689 (a : ℝ) : atom a 13689 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))) := by
  rw [show (13689:ℕ) = 3*4563 by decide, atomMul,decomp4563]
private theorem decomp14196 (a : ℝ) : atom a 14196 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (14196:ℕ) = 2*7098 by decide, atomMul,decomp7098]
private theorem decomp14872 (a : ℝ) : atom a 14872 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (14872:ℕ) = 2*7436 by decide, atomMul,decomp7436]
private theorem decomp15210 (a : ℝ) : atom a 15210 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))) := by
  rw [show (15210:ℕ) = 2*7605 by decide, atomMul,decomp7605]
private theorem decomp16224 (a : ℝ) : atom a 16224 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 13 * (atom a 13))))))) := by
  rw [show (16224:ℕ) = 2*8112 by decide, atomMul,decomp8112]
private theorem decomp16562 (a : ℝ) : atom a 16562 = atom a 2 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))) := by
  rw [show (16562:ℕ) = 2*8281 by decide, atomMul,decomp8281]
private theorem decomp16731 (a : ℝ) : atom a 16731 = atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (16731:ℕ) = 3*5577 by decide, atomMul,decomp5577]
private theorem decomp16900 (a : ℝ) : atom a 16900 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))) := by
  rw [show (16900:ℕ) = 2*8450 by decide, atomMul,decomp8450]
private theorem decomp17745 (a : ℝ) : atom a 17745 = atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))) := by
  rw [show (17745:ℕ) = 3*5915 by decide, atomMul,decomp5915]
private theorem decomp18252 (a : ℝ) : atom a 18252 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))) := by
  rw [show (18252:ℕ) = 2*9126 by decide, atomMul,decomp9126]
private theorem decomp18590 (a : ℝ) : atom a 18590 = atom a 2 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (18590:ℕ) = 2*9295 by decide, atomMul,decomp9295]
private theorem decomp18928 (a : ℝ) : atom a 18928 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (18928:ℕ) = 2*9464 by decide, atomMul,decomp9464]
private theorem decomp20280 (a : ℝ) : atom a 20280 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (20280:ℕ) = 2*10140 by decide, atomMul,decomp10140]
private theorem decomp20449 (a : ℝ) : atom a 20449 = atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))) := by
  rw [show (20449:ℕ) = 11*1859 by decide, atomMul,decomp1859]
private theorem decomp21294 (a : ℝ) : atom a 21294 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (21294:ℕ) = 2*10647 by decide, atomMul,decomp10647]
private theorem decomp21632 (a : ℝ) : atom a 21632 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (21632:ℕ) = 2*10816 by decide, atomMul,decomp10816]
private theorem decomp22308 (a : ℝ) : atom a 22308 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (22308:ℕ) = 2*11154 by decide, atomMul,decomp11154]
private theorem decomp22815 (a : ℝ) : atom a 22815 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))) := by
  rw [show (22815:ℕ) = 3*7605 by decide, atomMul,decomp7605]
private theorem decomp23660 (a : ℝ) : atom a 23660 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (23660:ℕ) = 2*11830 by decide, atomMul,decomp11830]
private theorem decomp24336 (a : ℝ) : atom a 24336 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))) := by
  rw [show (24336:ℕ) = 2*12168 by decide, atomMul,decomp12168]
private theorem decomp24843 (a : ℝ) : atom a 24843 = atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))) := by
  rw [show (24843:ℕ) = 3*8281 by decide, atomMul,decomp8281]
private theorem decomp25350 (a : ℝ) : atom a 25350 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))) := by
  rw [show (25350:ℕ) = 2*12675 by decide, atomMul,decomp12675]
private theorem decomp26026 (a : ℝ) : atom a 26026 = atom a 2 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (26026:ℕ) = 2*13013 by decide, atomMul,decomp13013]
private theorem decomp27040 (a : ℝ) : atom a 27040 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (27040:ℕ) = 2*13520 by decide, atomMul,decomp13520]
private theorem decomp27378 (a : ℝ) : atom a 27378 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))) := by
  rw [show (27378:ℕ) = 2*13689 by decide, atomMul,decomp13689]
private theorem decomp27885 (a : ℝ) : atom a 27885 = atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (27885:ℕ) = 3*9295 by decide, atomMul,decomp9295]
private theorem decomp28392 (a : ℝ) : atom a 28392 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (28392:ℕ) = 2*14196 by decide, atomMul,decomp14196]
private theorem decomp29575 (a : ℝ) : atom a 29575 = atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))) := by
  rw [show (29575:ℕ) = 5*5915 by decide, atomMul,decomp5915]
private theorem decomp29744 (a : ℝ) : atom a 29744 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (29744:ℕ) = 2*14872 by decide, atomMul,decomp14872]
private theorem decomp30420 (a : ℝ) : atom a 30420 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (30420:ℕ) = 2*15210 by decide, atomMul,decomp15210]
private theorem decomp31941 (a : ℝ) : atom a 31941 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (31941:ℕ) = 3*10647 by decide, atomMul,decomp10647]
private theorem decomp32448 (a : ℝ) : atom a 32448 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (32448:ℕ) = 2*16224 by decide, atomMul,decomp16224]
private theorem decomp33124 (a : ℝ) : atom a 33124 = atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (33124:ℕ) = 2*16562 by decide, atomMul,decomp16562]
private theorem decomp33462 (a : ℝ) : atom a 33462 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (33462:ℕ) = 2*16731 by decide, atomMul,decomp16731]
private theorem decomp33800 (a : ℝ) : atom a 33800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (33800:ℕ) = 2*16900 by decide, atomMul,decomp16900]
private theorem decomp35490 (a : ℝ) : atom a 35490 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (35490:ℕ) = 2*17745 by decide, atomMul,decomp17745]
private theorem decomp36504 (a : ℝ) : atom a 36504 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))) := by
  rw [show (36504:ℕ) = 2*18252 by decide, atomMul,decomp18252]
private theorem decomp37180 (a : ℝ) : atom a 37180 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (37180:ℕ) = 2*18590 by decide, atomMul,decomp18590]
private theorem decomp37856 (a : ℝ) : atom a 37856 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (37856:ℕ) = 2*18928 by decide, atomMul,decomp18928]
private theorem decomp38025 (a : ℝ) : atom a 38025 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))) := by
  rw [show (38025:ℕ) = 3*12675 by decide, atomMul,decomp12675]
private theorem decomp39039 (a : ℝ) : atom a 39039 = atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (39039:ℕ) = 3*13013 by decide, atomMul,decomp13013]
private theorem decomp40560 (a : ℝ) : atom a 40560 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (40560:ℕ) = 2*20280 by decide, atomMul,decomp20280]
private theorem decomp40898 (a : ℝ) : atom a 40898 = atom a 2 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (40898:ℕ) = 2*20449 by decide, atomMul,decomp20449]
private theorem decomp41067 (a : ℝ) : atom a 41067 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))) := by
  rw [show (41067:ℕ) = 3*13689 by decide, atomMul,decomp13689]
private theorem decomp41405 (a : ℝ) : atom a 41405 = atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))) := by
  rw [show (41405:ℕ) = 5*8281 by decide, atomMul,decomp8281]
private theorem decomp21125 (a : ℝ) : atom a 21125 = atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))) := by
  rw [show (21125:ℕ) = 5*4225 by decide, atomMul,decomp4225]
private theorem decomp42250 (a : ℝ) : atom a 42250 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))) := by
  rw [show (42250:ℕ) = 2*21125 by decide, atomMul,decomp21125]
private theorem decomp42588 (a : ℝ) : atom a 42588 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (42588:ℕ) = 2*21294 by decide, atomMul,decomp21294]
private theorem decomp43264 (a : ℝ) : atom a 43264 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (43264:ℕ) = 2*21632 by decide, atomMul,decomp21632]
private theorem decomp44616 (a : ℝ) : atom a 44616 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (44616:ℕ) = 2*22308 by decide, atomMul,decomp22308]
private theorem decomp45630 (a : ℝ) : atom a 45630 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (45630:ℕ) = 2*22815 by decide, atomMul,decomp22815]
private theorem decomp46475 (a : ℝ) : atom a 46475 = atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (46475:ℕ) = 5*9295 by decide, atomMul,decomp9295]
private theorem decomp47320 (a : ℝ) : atom a 47320 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (47320:ℕ) = 2*23660 by decide, atomMul,decomp23660]
private theorem decomp48672 (a : ℝ) : atom a 48672 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (48672:ℕ) = 2*24336 by decide, atomMul,decomp24336]
private theorem decomp49686 (a : ℝ) : atom a 49686 = atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (49686:ℕ) = 2*24843 by decide, atomMul,decomp24843]
private theorem decomp50193 (a : ℝ) : atom a 50193 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (50193:ℕ) = 3*16731 by decide, atomMul,decomp16731]
private theorem decomp50700 (a : ℝ) : atom a 50700 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (50700:ℕ) = 2*25350 by decide, atomMul,decomp25350]
private theorem decomp52052 (a : ℝ) : atom a 52052 = atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (52052:ℕ) = 2*26026 by decide, atomMul,decomp26026]
private theorem decomp53235 (a : ℝ) : atom a 53235 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (53235:ℕ) = 3*17745 by decide, atomMul,decomp17745]
private theorem decomp54080 (a : ℝ) : atom a 54080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (54080:ℕ) = 2*27040 by decide, atomMul,decomp27040]
private theorem decomp54756 (a : ℝ) : atom a 54756 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))) := by
  rw [show (54756:ℕ) = 2*27378 by decide, atomMul,decomp27378]
private theorem decomp55770 (a : ℝ) : atom a 55770 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (55770:ℕ) = 2*27885 by decide, atomMul,decomp27885]
private theorem decomp56784 (a : ℝ) : atom a 56784 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (56784:ℕ) = 2*28392 by decide, atomMul,decomp28392]
private theorem decomp59150 (a : ℝ) : atom a 59150 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (59150:ℕ) = 2*29575 by decide, atomMul,decomp29575]
private theorem decomp59488 (a : ℝ) : atom a 59488 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (59488:ℕ) = 2*29744 by decide, atomMul,decomp29744]
private theorem decomp60840 (a : ℝ) : atom a 60840 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (60840:ℕ) = 2*30420 by decide, atomMul,decomp30420]
private theorem decomp61347 (a : ℝ) : atom a 61347 = atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (61347:ℕ) = 3*20449 by decide, atomMul,decomp20449]
private theorem decomp63882 (a : ℝ) : atom a 63882 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (63882:ℕ) = 2*31941 by decide, atomMul,decomp31941]
private theorem decomp64896 (a : ℝ) : atom a 64896 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (64896:ℕ) = 2*32448 by decide, atomMul,decomp32448]
private theorem decomp65065 (a : ℝ) : atom a 65065 = atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (65065:ℕ) = 5*13013 by decide, atomMul,decomp13013]
private theorem decomp66248 (a : ℝ) : atom a 66248 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (66248:ℕ) = 2*33124 by decide, atomMul,decomp33124]
private theorem decomp66924 (a : ℝ) : atom a 66924 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (66924:ℕ) = 2*33462 by decide, atomMul,decomp33462]
private theorem decomp67600 (a : ℝ) : atom a 67600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (67600:ℕ) = 2*33800 by decide, atomMul,decomp33800]
private theorem decomp68445 (a : ℝ) : atom a 68445 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (68445:ℕ) = 3*22815 by decide, atomMul,decomp22815]
private theorem decomp70980 (a : ℝ) : atom a 70980 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (70980:ℕ) = 2*35490 by decide, atomMul,decomp35490]
private theorem decomp73008 (a : ℝ) : atom a 73008 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (73008:ℕ) = 2*36504 by decide, atomMul,decomp36504]
private theorem decomp74360 (a : ℝ) : atom a 74360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (74360:ℕ) = 2*37180 by decide, atomMul,decomp37180]
private theorem decomp74529 (a : ℝ) : atom a 74529 = atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (74529:ℕ) = 3*24843 by decide, atomMul,decomp24843]
private theorem decomp75712 (a : ℝ) : atom a 75712 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (75712:ℕ) = 2*37856 by decide, atomMul,decomp37856]
private theorem decomp76050 (a : ℝ) : atom a 76050 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (76050:ℕ) = 2*38025 by decide, atomMul,decomp38025]
private theorem decomp78078 (a : ℝ) : atom a 78078 = atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (78078:ℕ) = 2*39039 by decide, atomMul,decomp39039]
private theorem decomp81120 (a : ℝ) : atom a 81120 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (81120:ℕ) = 2*40560 by decide, atomMul,decomp40560]
private theorem decomp81796 (a : ℝ) : atom a 81796 = atom a 2 * (atom a 2 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (81796:ℕ) = 2*40898 by decide, atomMul,decomp40898]
private theorem decomp82134 (a : ℝ) : atom a 82134 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))) := by
  rw [show (82134:ℕ) = 2*41067 by decide, atomMul,decomp41067]
private theorem decomp82810 (a : ℝ) : atom a 82810 = atom a 2 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (82810:ℕ) = 2*41405 by decide, atomMul,decomp41405]
private theorem decomp83655 (a : ℝ) : atom a 83655 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (83655:ℕ) = 3*27885 by decide, atomMul,decomp27885]
private theorem decomp84500 (a : ℝ) : atom a 84500 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (84500:ℕ) = 2*42250 by decide, atomMul,decomp42250]
private theorem decomp85176 (a : ℝ) : atom a 85176 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (85176:ℕ) = 2*42588 by decide, atomMul,decomp42588]
private theorem decomp88725 (a : ℝ) : atom a 88725 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (88725:ℕ) = 3*29575 by decide, atomMul,decomp29575]
private theorem decomp89232 (a : ℝ) : atom a 89232 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (89232:ℕ) = 2*44616 by decide, atomMul,decomp44616]
private theorem decomp91091 (a : ℝ) : atom a 91091 = atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (91091:ℕ) = 7*13013 by decide, atomMul,decomp13013]
private theorem decomp91260 (a : ℝ) : atom a 91260 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (91260:ℕ) = 2*45630 by decide, atomMul,decomp45630]
private theorem decomp92950 (a : ℝ) : atom a 92950 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (92950:ℕ) = 2*46475 by decide, atomMul,decomp46475]
private theorem decomp94640 (a : ℝ) : atom a 94640 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (94640:ℕ) = 2*47320 by decide, atomMul,decomp47320]
private theorem decomp95823 (a : ℝ) : atom a 95823 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (95823:ℕ) = 3*31941 by decide, atomMul,decomp31941]
private theorem decomp97344 (a : ℝ) : atom a 97344 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (97344:ℕ) = 2*48672 by decide, atomMul,decomp48672]
private theorem decomp99372 (a : ℝ) : atom a 99372 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (99372:ℕ) = 2*49686 by decide, atomMul,decomp49686]
private theorem decomp100386 (a : ℝ) : atom a 100386 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (100386:ℕ) = 2*50193 by decide, atomMul,decomp50193]
private theorem decomp101400 (a : ℝ) : atom a 101400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (101400:ℕ) = 2*50700 by decide, atomMul,decomp50700]
private theorem decomp102245 (a : ℝ) : atom a 102245 = atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (102245:ℕ) = 5*20449 by decide, atomMul,decomp20449]
private theorem decomp104104 (a : ℝ) : atom a 104104 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (104104:ℕ) = 2*52052 by decide, atomMul,decomp52052]
private theorem decomp106470 (a : ℝ) : atom a 106470 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (106470:ℕ) = 2*53235 by decide, atomMul,decomp53235]
private theorem decomp108160 (a : ℝ) : atom a 108160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (108160:ℕ) = 2*54080 by decide, atomMul,decomp54080]
private theorem decomp109512 (a : ℝ) : atom a 109512 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (109512:ℕ) = 2*54756 by decide, atomMul,decomp54756]
private theorem decomp111540 (a : ℝ) : atom a 111540 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (111540:ℕ) = 2*55770 by decide, atomMul,decomp55770]
private theorem decomp113568 (a : ℝ) : atom a 113568 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (113568:ℕ) = 2*56784 by decide, atomMul,decomp56784]
private theorem decomp114075 (a : ℝ) : atom a 114075 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (114075:ℕ) = 3*38025 by decide, atomMul,decomp38025]
private theorem decomp117117 (a : ℝ) : atom a 117117 = atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (117117:ℕ) = 3*39039 by decide, atomMul,decomp39039]
private theorem decomp118300 (a : ℝ) : atom a 118300 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (118300:ℕ) = 2*59150 by decide, atomMul,decomp59150]
private theorem decomp118976 (a : ℝ) : atom a 118976 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (118976:ℕ) = 2*59488 by decide, atomMul,decomp59488]
private theorem decomp121680 (a : ℝ) : atom a 121680 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (121680:ℕ) = 2*60840 by decide, atomMul,decomp60840]
private theorem decomp122694 (a : ℝ) : atom a 122694 = atom a 2 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (122694:ℕ) = 2*61347 by decide, atomMul,decomp61347]
private theorem decomp124215 (a : ℝ) : atom a 124215 = atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (124215:ℕ) = 3*41405 by decide, atomMul,decomp41405]
private theorem decomp63375 (a : ℝ) : atom a 63375 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))) := by
  rw [show (63375:ℕ) = 3*21125 by decide, atomMul,decomp21125]
private theorem decomp126750 (a : ℝ) : atom a 126750 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (126750:ℕ) = 2*63375 by decide, atomMul,decomp63375]
private theorem decomp127764 (a : ℝ) : atom a 127764 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (127764:ℕ) = 2*63882 by decide, atomMul,decomp63882]
private theorem decomp129792 (a : ℝ) : atom a 129792 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (129792:ℕ) = 2*64896 by decide, atomMul,decomp64896]
private theorem decomp130130 (a : ℝ) : atom a 130130 = atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (130130:ℕ) = 2*65065 by decide, atomMul,decomp65065]
private theorem decomp132496 (a : ℝ) : atom a 132496 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (132496:ℕ) = 2*66248 by decide, atomMul,decomp66248]
private theorem decomp133848 (a : ℝ) : atom a 133848 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (133848:ℕ) = 2*66924 by decide, atomMul,decomp66924]
private theorem decomp135200 (a : ℝ) : atom a 135200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (135200:ℕ) = 2*67600 by decide, atomMul,decomp67600]
private theorem decomp136890 (a : ℝ) : atom a 136890 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (136890:ℕ) = 2*68445 by decide, atomMul,decomp68445]
private theorem decomp139425 (a : ℝ) : atom a 139425 = atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (139425:ℕ) = 3*46475 by decide, atomMul,decomp46475]
private theorem decomp141960 (a : ℝ) : atom a 141960 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (141960:ℕ) = 2*70980 by decide, atomMul,decomp70980]
private theorem decomp143143 (a : ℝ) : atom a 143143 = atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))) := by
  rw [show (143143:ℕ) = 7*20449 by decide, atomMul,decomp20449]
private theorem decomp146016 (a : ℝ) : atom a 146016 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (146016:ℕ) = 2*73008 by decide, atomMul,decomp73008]
private theorem decomp148720 (a : ℝ) : atom a 148720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (148720:ℕ) = 2*74360 by decide, atomMul,decomp74360]
private theorem decomp149058 (a : ℝ) : atom a 149058 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (149058:ℕ) = 2*74529 by decide, atomMul,decomp74529]
private theorem decomp150579 (a : ℝ) : atom a 150579 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (150579:ℕ) = 3*50193 by decide, atomMul,decomp50193]
private theorem decomp151424 (a : ℝ) : atom a 151424 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (151424:ℕ) = 2*75712 by decide, atomMul,decomp75712]
private theorem decomp152100 (a : ℝ) : atom a 152100 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (152100:ℕ) = 2*76050 by decide, atomMul,decomp76050]
private theorem decomp156156 (a : ℝ) : atom a 156156 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (156156:ℕ) = 2*78078 by decide, atomMul,decomp78078]
private theorem decomp159705 (a : ℝ) : atom a 159705 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (159705:ℕ) = 3*53235 by decide, atomMul,decomp53235]
private theorem decomp162240 (a : ℝ) : atom a 162240 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (162240:ℕ) = 2*81120 by decide, atomMul,decomp81120]
private theorem decomp163592 (a : ℝ) : atom a 163592 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (163592:ℕ) = 2*81796 by decide, atomMul,decomp81796]
private theorem decomp164268 (a : ℝ) : atom a 164268 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (164268:ℕ) = 2*82134 by decide, atomMul,decomp82134]
private theorem decomp165620 (a : ℝ) : atom a 165620 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (165620:ℕ) = 2*82810 by decide, atomMul,decomp82810]
private theorem decomp167310 (a : ℝ) : atom a 167310 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (167310:ℕ) = 2*83655 by decide, atomMul,decomp83655]
private theorem decomp169000 (a : ℝ) : atom a 169000 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (169000:ℕ) = 2*84500 by decide, atomMul,decomp84500]
private theorem decomp170352 (a : ℝ) : atom a 170352 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (170352:ℕ) = 2*85176 by decide, atomMul,decomp85176]
private theorem decomp177450 (a : ℝ) : atom a 177450 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (177450:ℕ) = 2*88725 by decide, atomMul,decomp88725]
private theorem decomp178464 (a : ℝ) : atom a 178464 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (178464:ℕ) = 2*89232 by decide, atomMul,decomp89232]
private theorem decomp182182 (a : ℝ) : atom a 182182 = atom a 2 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (182182:ℕ) = 2*91091 by decide, atomMul,decomp91091]
private theorem decomp182520 (a : ℝ) : atom a 182520 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (182520:ℕ) = 2*91260 by decide, atomMul,decomp91260]
private theorem decomp184041 (a : ℝ) : atom a 184041 = atom a 3 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (184041:ℕ) = 3*61347 by decide, atomMul,decomp61347]
private theorem decomp185900 (a : ℝ) : atom a 185900 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (185900:ℕ) = 2*92950 by decide, atomMul,decomp92950]
private theorem decomp189280 (a : ℝ) : atom a 189280 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (189280:ℕ) = 2*94640 by decide, atomMul,decomp94640]
private theorem decomp191646 (a : ℝ) : atom a 191646 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (191646:ℕ) = 2*95823 by decide, atomMul,decomp95823]
private theorem decomp194688 (a : ℝ) : atom a 194688 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (194688:ℕ) = 2*97344 by decide, atomMul,decomp97344]
private theorem decomp195195 (a : ℝ) : atom a 195195 = atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (195195:ℕ) = 3*65065 by decide, atomMul,decomp65065]
private theorem decomp198744 (a : ℝ) : atom a 198744 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (198744:ℕ) = 2*99372 by decide, atomMul,decomp99372]
private theorem decomp200772 (a : ℝ) : atom a 200772 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (200772:ℕ) = 2*100386 by decide, atomMul,decomp100386]
private theorem decomp202800 (a : ℝ) : atom a 202800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (202800:ℕ) = 2*101400 by decide, atomMul,decomp101400]
private theorem decomp204490 (a : ℝ) : atom a 204490 = atom a 2 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (204490:ℕ) = 2*102245 by decide, atomMul,decomp102245]
private theorem decomp205335 (a : ℝ) : atom a 205335 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (205335:ℕ) = 3*68445 by decide, atomMul,decomp68445]
private theorem decomp207025 (a : ℝ) : atom a 207025 = atom a 5 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (207025:ℕ) = 5*41405 by decide, atomMul,decomp41405]
private theorem decomp208208 (a : ℝ) : atom a 208208 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (208208:ℕ) = 2*104104 by decide, atomMul,decomp104104]
private theorem decomp212940 (a : ℝ) : atom a 212940 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (212940:ℕ) = 2*106470 by decide, atomMul,decomp106470]
private theorem decomp216320 (a : ℝ) : atom a 216320 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (216320:ℕ) = 2*108160 by decide, atomMul,decomp108160]
private theorem decomp219024 (a : ℝ) : atom a 219024 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (219024:ℕ) = 2*109512 by decide, atomMul,decomp109512]
private theorem decomp223080 (a : ℝ) : atom a 223080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (223080:ℕ) = 2*111540 by decide, atomMul,decomp111540]
private theorem decomp223587 (a : ℝ) : atom a 223587 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (223587:ℕ) = 3*74529 by decide, atomMul,decomp74529]
private theorem decomp227136 (a : ℝ) : atom a 227136 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (227136:ℕ) = 2*113568 by decide, atomMul,decomp113568]
private theorem decomp228150 (a : ℝ) : atom a 228150 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (228150:ℕ) = 2*114075 by decide, atomMul,decomp114075]
private theorem decomp234234 (a : ℝ) : atom a 234234 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (234234:ℕ) = 2*117117 by decide, atomMul,decomp117117]
private theorem decomp236600 (a : ℝ) : atom a 236600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (236600:ℕ) = 2*118300 by decide, atomMul,decomp118300]
private theorem decomp237952 (a : ℝ) : atom a 237952 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (237952:ℕ) = 2*118976 by decide, atomMul,decomp118976]
private theorem decomp243360 (a : ℝ) : atom a 243360 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (243360:ℕ) = 2*121680 by decide, atomMul,decomp121680]
private theorem decomp245388 (a : ℝ) : atom a 245388 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (245388:ℕ) = 2*122694 by decide, atomMul,decomp122694]
private theorem decomp248430 (a : ℝ) : atom a 248430 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (248430:ℕ) = 2*124215 by decide, atomMul,decomp124215]
private theorem decomp250965 (a : ℝ) : atom a 250965 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (250965:ℕ) = 3*83655 by decide, atomMul,decomp83655]
private theorem decomp253500 (a : ℝ) : atom a 253500 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (253500:ℕ) = 2*126750 by decide, atomMul,decomp126750]
private theorem decomp255528 (a : ℝ) : atom a 255528 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (255528:ℕ) = 2*127764 by decide, atomMul,decomp127764]
private theorem decomp260260 (a : ℝ) : atom a 260260 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (260260:ℕ) = 2*130130 by decide, atomMul,decomp130130]
private theorem decomp264992 (a : ℝ) : atom a 264992 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (264992:ℕ) = 2*132496 by decide, atomMul,decomp132496]
private theorem decomp266175 (a : ℝ) : atom a 266175 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (266175:ℕ) = 3*88725 by decide, atomMul,decomp88725]
private theorem decomp267696 (a : ℝ) : atom a 267696 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (267696:ℕ) = 2*133848 by decide, atomMul,decomp133848]
private theorem decomp270400 (a : ℝ) : atom a 270400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (270400:ℕ) = 2*135200 by decide, atomMul,decomp135200]
private theorem decomp273273 (a : ℝ) : atom a 273273 = atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (273273:ℕ) = 3*91091 by decide, atomMul,decomp91091]
private theorem decomp273780 (a : ℝ) : atom a 273780 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (273780:ℕ) = 2*136890 by decide, atomMul,decomp136890]
private theorem decomp278850 (a : ℝ) : atom a 278850 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (278850:ℕ) = 2*139425 by decide, atomMul,decomp139425]
private theorem decomp283920 (a : ℝ) : atom a 283920 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (283920:ℕ) = 2*141960 by decide, atomMul,decomp141960]
private theorem decomp286286 (a : ℝ) : atom a 286286 = atom a 2 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (286286:ℕ) = 2*143143 by decide, atomMul,decomp143143]
private theorem decomp287469 (a : ℝ) : atom a 287469 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (287469:ℕ) = 3*95823 by decide, atomMul,decomp95823]
private theorem decomp292032 (a : ℝ) : atom a 292032 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (292032:ℕ) = 2*146016 by decide, atomMul,decomp146016]
private theorem decomp147875 (a : ℝ) : atom a 147875 = atom a 5 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))) := by
  rw [show (147875:ℕ) = 5*29575 by decide, atomMul,decomp29575]
private theorem decomp295750 (a : ℝ) : atom a 295750 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (295750:ℕ) = 2*147875 by decide, atomMul,decomp147875]
private theorem decomp297440 (a : ℝ) : atom a 297440 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (297440:ℕ) = 2*148720 by decide, atomMul,decomp148720]
private theorem decomp298116 (a : ℝ) : atom a 298116 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (298116:ℕ) = 2*149058 by decide, atomMul,decomp149058]
private theorem decomp301158 (a : ℝ) : atom a 301158 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (301158:ℕ) = 2*150579 by decide, atomMul,decomp150579]
private theorem decomp302848 (a : ℝ) : atom a 302848 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (302848:ℕ) = 2*151424 by decide, atomMul,decomp151424]
private theorem decomp304200 (a : ℝ) : atom a 304200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (304200:ℕ) = 2*152100 by decide, atomMul,decomp152100]
private theorem decomp306735 (a : ℝ) : atom a 306735 = atom a 3 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (306735:ℕ) = 3*102245 by decide, atomMul,decomp102245]
private theorem decomp312312 (a : ℝ) : atom a 312312 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (312312:ℕ) = 2*156156 by decide, atomMul,decomp156156]
private theorem decomp319410 (a : ℝ) : atom a 319410 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (319410:ℕ) = 2*159705 by decide, atomMul,decomp159705]
private theorem decomp324480 (a : ℝ) : atom a 324480 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (324480:ℕ) = 2*162240 by decide, atomMul,decomp162240]
private theorem decomp325325 (a : ℝ) : atom a 325325 = atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (325325:ℕ) = 5*65065 by decide, atomMul,decomp65065]
private theorem decomp327184 (a : ℝ) : atom a 327184 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (327184:ℕ) = 2*163592 by decide, atomMul,decomp163592]
private theorem decomp328536 (a : ℝ) : atom a 328536 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (328536:ℕ) = 2*164268 by decide, atomMul,decomp164268]
private theorem decomp331240 (a : ℝ) : atom a 331240 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (331240:ℕ) = 2*165620 by decide, atomMul,decomp165620]
private theorem decomp334620 (a : ℝ) : atom a 334620 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (334620:ℕ) = 2*167310 by decide, atomMul,decomp167310]
private theorem decomp338000 (a : ℝ) : atom a 338000 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (338000:ℕ) = 2*169000 by decide, atomMul,decomp169000]
private theorem decomp340704 (a : ℝ) : atom a 340704 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (340704:ℕ) = 2*170352 by decide, atomMul,decomp170352]
private theorem decomp342225 (a : ℝ) : atom a 342225 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (342225:ℕ) = 3*114075 by decide, atomMul,decomp114075]
private theorem decomp351351 (a : ℝ) : atom a 351351 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (351351:ℕ) = 3*117117 by decide, atomMul,decomp117117]
private theorem decomp354900 (a : ℝ) : atom a 354900 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (354900:ℕ) = 2*177450 by decide, atomMul,decomp177450]
private theorem decomp356928 (a : ℝ) : atom a 356928 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (356928:ℕ) = 2*178464 by decide, atomMul,decomp178464]
private theorem decomp364364 (a : ℝ) : atom a 364364 = atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (364364:ℕ) = 2*182182 by decide, atomMul,decomp182182]
private theorem decomp365040 (a : ℝ) : atom a 365040 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (365040:ℕ) = 2*182520 by decide, atomMul,decomp182520]
private theorem decomp368082 (a : ℝ) : atom a 368082 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (368082:ℕ) = 2*184041 by decide, atomMul,decomp184041]
private theorem decomp371800 (a : ℝ) : atom a 371800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (371800:ℕ) = 2*185900 by decide, atomMul,decomp185900]
private theorem decomp372645 (a : ℝ) : atom a 372645 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (372645:ℕ) = 3*124215 by decide, atomMul,decomp124215]
private theorem decomp378560 (a : ℝ) : atom a 378560 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (378560:ℕ) = 2*189280 by decide, atomMul,decomp189280]
private theorem decomp190125 (a : ℝ) : atom a 190125 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))) := by
  rw [show (190125:ℕ) = 3*63375 by decide, atomMul,decomp63375]
private theorem decomp380250 (a : ℝ) : atom a 380250 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))) := by
  rw [show (380250:ℕ) = 2*190125 by decide, atomMul,decomp190125]
private theorem decomp383292 (a : ℝ) : atom a 383292 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (383292:ℕ) = 2*191646 by decide, atomMul,decomp191646]
private theorem decomp389376 (a : ℝ) : atom a 389376 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (389376:ℕ) = 2*194688 by decide, atomMul,decomp194688]
private theorem decomp390390 (a : ℝ) : atom a 390390 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (390390:ℕ) = 2*195195 by decide, atomMul,decomp195195]
private theorem decomp397488 (a : ℝ) : atom a 397488 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (397488:ℕ) = 2*198744 by decide, atomMul,decomp198744]
private theorem decomp401544 (a : ℝ) : atom a 401544 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (401544:ℕ) = 2*200772 by decide, atomMul,decomp200772]
private theorem decomp405600 (a : ℝ) : atom a 405600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (405600:ℕ) = 2*202800 by decide, atomMul,decomp202800]
private theorem decomp408980 (a : ℝ) : atom a 408980 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (408980:ℕ) = 2*204490 by decide, atomMul,decomp204490]
private theorem decomp410670 (a : ℝ) : atom a 410670 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (410670:ℕ) = 2*205335 by decide, atomMul,decomp205335]
private theorem decomp414050 (a : ℝ) : atom a 414050 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))) := by
  rw [show (414050:ℕ) = 2*207025 by decide, atomMul,decomp207025]
private theorem decomp416416 (a : ℝ) : atom a 416416 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (416416:ℕ) = 2*208208 by decide, atomMul,decomp208208]
private theorem decomp418275 (a : ℝ) : atom a 418275 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (418275:ℕ) = 3*139425 by decide, atomMul,decomp139425]
private theorem decomp425880 (a : ℝ) : atom a 425880 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (425880:ℕ) = 2*212940 by decide, atomMul,decomp212940]
private theorem decomp429429 (a : ℝ) : atom a 429429 = atom a 3 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (429429:ℕ) = 3*143143 by decide, atomMul,decomp143143]
private theorem decomp438048 (a : ℝ) : atom a 438048 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (438048:ℕ) = 2*219024 by decide, atomMul,decomp219024]
private theorem decomp446160 (a : ℝ) : atom a 446160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (446160:ℕ) = 2*223080 by decide, atomMul,decomp223080]
private theorem decomp447174 (a : ℝ) : atom a 447174 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (447174:ℕ) = 2*223587 by decide, atomMul,decomp223587]
private theorem decomp451737 (a : ℝ) : atom a 451737 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (451737:ℕ) = 3*150579 by decide, atomMul,decomp150579]
private theorem decomp454272 (a : ℝ) : atom a 454272 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (454272:ℕ) = 2*227136 by decide, atomMul,decomp227136]
private theorem decomp455455 (a : ℝ) : atom a 455455 = atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (455455:ℕ) = 5*91091 by decide, atomMul,decomp91091]
private theorem decomp456300 (a : ℝ) : atom a 456300 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (456300:ℕ) = 2*228150 by decide, atomMul,decomp228150]
private theorem decomp232375 (a : ℝ) : atom a 232375 = atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (232375:ℕ) = 5*46475 by decide, atomMul,decomp46475]
private theorem decomp464750 (a : ℝ) : atom a 464750 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (464750:ℕ) = 2*232375 by decide, atomMul,decomp232375]
private theorem decomp468468 (a : ℝ) : atom a 468468 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (468468:ℕ) = 2*234234 by decide, atomMul,decomp234234]
private theorem decomp473200 (a : ℝ) : atom a 473200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (473200:ℕ) = 2*236600 by decide, atomMul,decomp236600]
private theorem decomp475904 (a : ℝ) : atom a 475904 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (475904:ℕ) = 2*237952 by decide, atomMul,decomp237952]
private theorem decomp479115 (a : ℝ) : atom a 479115 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (479115:ℕ) = 3*159705 by decide, atomMul,decomp159705]
private theorem decomp486720 (a : ℝ) : atom a 486720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (486720:ℕ) = 2*243360 by decide, atomMul,decomp243360]
private theorem decomp490776 (a : ℝ) : atom a 490776 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (490776:ℕ) = 2*245388 by decide, atomMul,decomp245388]
private theorem decomp496860 (a : ℝ) : atom a 496860 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (496860:ℕ) = 2*248430 by decide, atomMul,decomp248430]
private theorem decomp501930 (a : ℝ) : atom a 501930 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (501930:ℕ) = 2*250965 by decide, atomMul,decomp250965]
private theorem decomp507000 (a : ℝ) : atom a 507000 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (507000:ℕ) = 2*253500 by decide, atomMul,decomp253500]
private theorem decomp511056 (a : ℝ) : atom a 511056 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (511056:ℕ) = 2*255528 by decide, atomMul,decomp255528]
private theorem decomp511225 (a : ℝ) : atom a 511225 = atom a 5 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (511225:ℕ) = 5*102245 by decide, atomMul,decomp102245]
private theorem decomp520520 (a : ℝ) : atom a 520520 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (520520:ℕ) = 2*260260 by decide, atomMul,decomp260260]
private theorem decomp529984 (a : ℝ) : atom a 529984 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (529984:ℕ) = 2*264992 by decide, atomMul,decomp264992]
private theorem decomp532350 (a : ℝ) : atom a 532350 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (532350:ℕ) = 2*266175 by decide, atomMul,decomp266175]
private theorem decomp535392 (a : ℝ) : atom a 535392 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (535392:ℕ) = 2*267696 by decide, atomMul,decomp267696]
private theorem decomp540800 (a : ℝ) : atom a 540800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (540800:ℕ) = 2*270400 by decide, atomMul,decomp270400]
private theorem decomp546546 (a : ℝ) : atom a 546546 = atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (546546:ℕ) = 2*273273 by decide, atomMul,decomp273273]
private theorem decomp547560 (a : ℝ) : atom a 547560 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (547560:ℕ) = 2*273780 by decide, atomMul,decomp273780]
private theorem decomp552123 (a : ℝ) : atom a 552123 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (552123:ℕ) = 3*184041 by decide, atomMul,decomp184041]
private theorem decomp557700 (a : ℝ) : atom a 557700 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (557700:ℕ) = 2*278850 by decide, atomMul,decomp278850]
private theorem decomp567840 (a : ℝ) : atom a 567840 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (567840:ℕ) = 2*283920 by decide, atomMul,decomp283920]
private theorem decomp572572 (a : ℝ) : atom a 572572 = atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (572572:ℕ) = 2*286286 by decide, atomMul,decomp286286]
private theorem decomp574938 (a : ℝ) : atom a 574938 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (574938:ℕ) = 2*287469 by decide, atomMul,decomp287469]
private theorem decomp584064 (a : ℝ) : atom a 584064 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (584064:ℕ) = 2*292032 by decide, atomMul,decomp292032]
private theorem decomp585585 (a : ℝ) : atom a 585585 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (585585:ℕ) = 3*195195 by decide, atomMul,decomp195195]
private theorem decomp591500 (a : ℝ) : atom a 591500 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (591500:ℕ) = 2*295750 by decide, atomMul,decomp295750]
private theorem decomp594880 (a : ℝ) : atom a 594880 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (594880:ℕ) = 2*297440 by decide, atomMul,decomp297440]
private theorem decomp596232 (a : ℝ) : atom a 596232 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (596232:ℕ) = 2*298116 by decide, atomMul,decomp298116]
private theorem decomp602316 (a : ℝ) : atom a 602316 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (602316:ℕ) = 2*301158 by decide, atomMul,decomp301158]
private theorem decomp608400 (a : ℝ) : atom a 608400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (608400:ℕ) = 2*304200 by decide, atomMul,decomp304200]
private theorem decomp613470 (a : ℝ) : atom a 613470 = atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (613470:ℕ) = 2*306735 by decide, atomMul,decomp306735]
private theorem decomp624624 (a : ℝ) : atom a 624624 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (624624:ℕ) = 2*312312 by decide, atomMul,decomp312312]
private theorem decomp638820 (a : ℝ) : atom a 638820 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (638820:ℕ) = 2*319410 by decide, atomMul,decomp319410]
private theorem decomp648960 (a : ℝ) : atom a 648960 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (648960:ℕ) = 2*324480 by decide, atomMul,decomp324480]
private theorem decomp650650 (a : ℝ) : atom a 650650 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (650650:ℕ) = 2*325325 by decide, atomMul,decomp325325]
private theorem decomp654368 (a : ℝ) : atom a 654368 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (654368:ℕ) = 2*327184 by decide, atomMul,decomp327184]
private theorem decomp657072 (a : ℝ) : atom a 657072 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (657072:ℕ) = 2*328536 by decide, atomMul,decomp328536]
private theorem decomp662480 (a : ℝ) : atom a 662480 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (662480:ℕ) = 2*331240 by decide, atomMul,decomp331240]
private theorem decomp669240 (a : ℝ) : atom a 669240 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (669240:ℕ) = 2*334620 by decide, atomMul,decomp334620]
private theorem decomp670761 (a : ℝ) : atom a 670761 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (670761:ℕ) = 3*223587 by decide, atomMul,decomp223587]
private theorem decomp681408 (a : ℝ) : atom a 681408 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (681408:ℕ) = 2*340704 by decide, atomMul,decomp340704]
private theorem decomp684450 (a : ℝ) : atom a 684450 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (684450:ℕ) = 2*342225 by decide, atomMul,decomp342225]
private theorem decomp702702 (a : ℝ) : atom a 702702 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (702702:ℕ) = 2*351351 by decide, atomMul,decomp351351]
private theorem decomp709800 (a : ℝ) : atom a 709800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (709800:ℕ) = 2*354900 by decide, atomMul,decomp354900]
private theorem decomp713856 (a : ℝ) : atom a 713856 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (713856:ℕ) = 2*356928 by decide, atomMul,decomp356928]
private theorem decomp715715 (a : ℝ) : atom a 715715 = atom a 5 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (715715:ℕ) = 5*143143 by decide, atomMul,decomp143143]
private theorem decomp728728 (a : ℝ) : atom a 728728 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (728728:ℕ) = 2*364364 by decide, atomMul,decomp364364]
private theorem decomp730080 (a : ℝ) : atom a 730080 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (730080:ℕ) = 2*365040 by decide, atomMul,decomp365040]
private theorem decomp736164 (a : ℝ) : atom a 736164 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (736164:ℕ) = 2*368082 by decide, atomMul,decomp368082]
private theorem decomp743600 (a : ℝ) : atom a 743600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (743600:ℕ) = 2*371800 by decide, atomMul,decomp371800]
private theorem decomp745290 (a : ℝ) : atom a 745290 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (745290:ℕ) = 2*372645 by decide, atomMul,decomp372645]
private theorem decomp752895 (a : ℝ) : atom a 752895 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (752895:ℕ) = 3*250965 by decide, atomMul,decomp250965]
private theorem decomp757120 (a : ℝ) : atom a 757120 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (757120:ℕ) = 2*378560 by decide, atomMul,decomp378560]
private theorem decomp760500 (a : ℝ) : atom a 760500 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (760500:ℕ) = 2*380250 by decide, atomMul,decomp380250]
private theorem decomp766584 (a : ℝ) : atom a 766584 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (766584:ℕ) = 2*383292 by decide, atomMul,decomp383292]
private theorem decomp780780 (a : ℝ) : atom a 780780 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (780780:ℕ) = 2*390390 by decide, atomMul,decomp390390]
private theorem decomp794976 (a : ℝ) : atom a 794976 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (794976:ℕ) = 2*397488 by decide, atomMul,decomp397488]
private theorem decomp803088 (a : ℝ) : atom a 803088 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (803088:ℕ) = 2*401544 by decide, atomMul,decomp401544]
private theorem decomp811200 (a : ℝ) : atom a 811200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (811200:ℕ) = 2*405600 by decide, atomMul,decomp405600]
private theorem decomp817960 (a : ℝ) : atom a 817960 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (817960:ℕ) = 2*408980 by decide, atomMul,decomp408980]
private theorem decomp819819 (a : ℝ) : atom a 819819 = atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (819819:ℕ) = 3*273273 by decide, atomMul,decomp273273]
private theorem decomp821340 (a : ℝ) : atom a 821340 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (821340:ℕ) = 2*410670 by decide, atomMul,decomp410670]
private theorem decomp828100 (a : ℝ) : atom a 828100 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))) := by
  rw [show (828100:ℕ) = 2*414050 by decide, atomMul,decomp414050]
private theorem decomp832832 (a : ℝ) : atom a 832832 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (832832:ℕ) = 2*416416 by decide, atomMul,decomp416416]
private theorem decomp836550 (a : ℝ) : atom a 836550 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (836550:ℕ) = 2*418275 by decide, atomMul,decomp418275]
private theorem decomp851760 (a : ℝ) : atom a 851760 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (851760:ℕ) = 2*425880 by decide, atomMul,decomp425880]
private theorem decomp858858 (a : ℝ) : atom a 858858 = atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (858858:ℕ) = 2*429429 by decide, atomMul,decomp429429]
private theorem decomp876096 (a : ℝ) : atom a 876096 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (876096:ℕ) = 2*438048 by decide, atomMul,decomp438048]
private theorem decomp892320 (a : ℝ) : atom a 892320 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (892320:ℕ) = 2*446160 by decide, atomMul,decomp446160]
private theorem decomp894348 (a : ℝ) : atom a 894348 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (894348:ℕ) = 2*447174 by decide, atomMul,decomp447174]
private theorem decomp903474 (a : ℝ) : atom a 903474 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (903474:ℕ) = 2*451737 by decide, atomMul,decomp451737]
private theorem decomp908544 (a : ℝ) : atom a 908544 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (908544:ℕ) = 2*454272 by decide, atomMul,decomp454272]
private theorem decomp910910 (a : ℝ) : atom a 910910 = atom a 2 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (910910:ℕ) = 2*455455 by decide, atomMul,decomp455455]
private theorem decomp912600 (a : ℝ) : atom a 912600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (912600:ℕ) = 2*456300 by decide, atomMul,decomp456300]
private theorem decomp920205 (a : ℝ) : atom a 920205 = atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (920205:ℕ) = 3*306735 by decide, atomMul,decomp306735]
private theorem decomp929500 (a : ℝ) : atom a 929500 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (929500:ℕ) = 2*464750 by decide, atomMul,decomp464750]
private theorem decomp936936 (a : ℝ) : atom a 936936 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (936936:ℕ) = 2*468468 by decide, atomMul,decomp468468]
private theorem decomp946400 (a : ℝ) : atom a 946400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (946400:ℕ) = 2*473200 by decide, atomMul,decomp473200]
private theorem decomp958230 (a : ℝ) : atom a 958230 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (958230:ℕ) = 2*479115 by decide, atomMul,decomp479115]
private theorem decomp973440 (a : ℝ) : atom a 973440 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (973440:ℕ) = 2*486720 by decide, atomMul,decomp486720]
private theorem decomp981552 (a : ℝ) : atom a 981552 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (981552:ℕ) = 2*490776 by decide, atomMul,decomp490776]
private theorem decomp993720 (a : ℝ) : atom a 993720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (993720:ℕ) = 2*496860 by decide, atomMul,decomp496860]
private theorem decomp1002001 (a : ℝ) : atom a 1002001 = atom a 7 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))) := by
  rw [show (1002001:ℕ) = 7*143143 by decide, atomMul,decomp143143]
private theorem decomp1003860 (a : ℝ) : atom a 1003860 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1003860:ℕ) = 2*501930 by decide, atomMul,decomp501930]
private theorem decomp1022112 (a : ℝ) : atom a 1022112 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1022112:ℕ) = 2*511056 by decide, atomMul,decomp511056]
private theorem decomp1022450 (a : ℝ) : atom a 1022450 = atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (1022450:ℕ) = 2*511225 by decide, atomMul,decomp511225]
private theorem decomp1041040 (a : ℝ) : atom a 1041040 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1041040:ℕ) = 2*520520 by decide, atomMul,decomp520520]
private theorem decomp1054053 (a : ℝ) : atom a 1054053 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1054053:ℕ) = 3*351351 by decide, atomMul,decomp351351]
private theorem decomp1064700 (a : ℝ) : atom a 1064700 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1064700:ℕ) = 2*532350 by decide, atomMul,decomp532350]
private theorem decomp1070784 (a : ℝ) : atom a 1070784 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1070784:ℕ) = 2*535392 by decide, atomMul,decomp535392]
private theorem decomp1093092 (a : ℝ) : atom a 1093092 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1093092:ℕ) = 2*546546 by decide, atomMul,decomp546546]
private theorem decomp1095120 (a : ℝ) : atom a 1095120 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1095120:ℕ) = 2*547560 by decide, atomMul,decomp547560]
private theorem decomp1104246 (a : ℝ) : atom a 1104246 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1104246:ℕ) = 2*552123 by decide, atomMul,decomp552123]
private theorem decomp1115400 (a : ℝ) : atom a 1115400 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1115400:ℕ) = 2*557700 by decide, atomMul,decomp557700]
private theorem decomp1135680 (a : ℝ) : atom a 1135680 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1135680:ℕ) = 2*567840 by decide, atomMul,decomp567840]
private theorem decomp1145144 (a : ℝ) : atom a 1145144 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1145144:ℕ) = 2*572572 by decide, atomMul,decomp572572]
private theorem decomp1149876 (a : ℝ) : atom a 1149876 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1149876:ℕ) = 2*574938 by decide, atomMul,decomp574938]
private theorem decomp1168128 (a : ℝ) : atom a 1168128 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13)))))))))))) := by
  rw [show (1168128:ℕ) = 2*584064 by decide, atomMul,decomp584064]
private theorem decomp1171170 (a : ℝ) : atom a 1171170 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1171170:ℕ) = 2*585585 by decide, atomMul,decomp585585]
private theorem decomp1189760 (a : ℝ) : atom a 1189760 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1189760:ℕ) = 2*594880 by decide, atomMul,decomp594880]
private theorem decomp1192464 (a : ℝ) : atom a 1192464 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1192464:ℕ) = 2*596232 by decide, atomMul,decomp596232]
private theorem decomp1204632 (a : ℝ) : atom a 1204632 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1204632:ℕ) = 2*602316 by decide, atomMul,decomp602316]
private theorem decomp1216800 (a : ℝ) : atom a 1216800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1216800:ℕ) = 2*608400 by decide, atomMul,decomp608400]
private theorem decomp1226940 (a : ℝ) : atom a 1226940 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1226940:ℕ) = 2*613470 by decide, atomMul,decomp613470]
private theorem decomp1249248 (a : ℝ) : atom a 1249248 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1249248:ℕ) = 2*624624 by decide, atomMul,decomp624624]
private theorem decomp1277640 (a : ℝ) : atom a 1277640 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1277640:ℕ) = 2*638820 by decide, atomMul,decomp638820]
private theorem decomp1288287 (a : ℝ) : atom a 1288287 = atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (1288287:ℕ) = 3*429429 by decide, atomMul,decomp429429]
private theorem decomp1301300 (a : ℝ) : atom a 1301300 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1301300:ℕ) = 2*650650 by decide, atomMul,decomp650650]
private theorem decomp1308736 (a : ℝ) : atom a 1308736 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1308736:ℕ) = 2*654368 by decide, atomMul,decomp654368]
private theorem decomp1314144 (a : ℝ) : atom a 1314144 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (1314144:ℕ) = 2*657072 by decide, atomMul,decomp657072]
private theorem decomp1338480 (a : ℝ) : atom a 1338480 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1338480:ℕ) = 2*669240 by decide, atomMul,decomp669240]
private theorem decomp1362816 (a : ℝ) : atom a 1362816 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (1362816:ℕ) = 2*681408 by decide, atomMul,decomp681408]
private theorem decomp1368900 (a : ℝ) : atom a 1368900 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1368900:ℕ) = 2*684450 by decide, atomMul,decomp684450]
private theorem decomp1405404 (a : ℝ) : atom a 1405404 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1405404:ℕ) = 2*702702 by decide, atomMul,decomp702702]
private theorem decomp1419600 (a : ℝ) : atom a 1419600 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1419600:ℕ) = 2*709800 by decide, atomMul,decomp709800]
private theorem decomp1427712 (a : ℝ) : atom a 1427712 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (1427712:ℕ) = 2*713856 by decide, atomMul,decomp713856]
private theorem decomp1431430 (a : ℝ) : atom a 1431430 = atom a 2 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))) := by
  rw [show (1431430:ℕ) = 2*715715 by decide, atomMul,decomp715715]
private theorem decomp1460160 (a : ℝ) : atom a 1460160 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (1460160:ℕ) = 2*730080 by decide, atomMul,decomp730080]
private theorem decomp1472328 (a : ℝ) : atom a 1472328 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1472328:ℕ) = 2*736164 by decide, atomMul,decomp736164]
private theorem decomp1487200 (a : ℝ) : atom a 1487200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1487200:ℕ) = 2*743600 by decide, atomMul,decomp743600]
private theorem decomp1505790 (a : ℝ) : atom a 1505790 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1505790:ℕ) = 2*752895 by decide, atomMul,decomp752895]
private theorem decomp1533168 (a : ℝ) : atom a 1533168 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1533168:ℕ) = 2*766584 by decide, atomMul,decomp766584]
private theorem decomp1561560 (a : ℝ) : atom a 1561560 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1561560:ℕ) = 2*780780 by decide, atomMul,decomp780780]
private theorem decomp1606176 (a : ℝ) : atom a 1606176 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1606176:ℕ) = 2*803088 by decide, atomMul,decomp803088]
private theorem decomp1635920 (a : ℝ) : atom a 1635920 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1635920:ℕ) = 2*817960 by decide, atomMul,decomp817960]
private theorem decomp1642680 (a : ℝ) : atom a 1642680 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1642680:ℕ) = 2*821340 by decide, atomMul,decomp821340]
private theorem decomp1656369 (a : ℝ) : atom a 1656369 = atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1656369:ℕ) = 3*552123 by decide, atomMul,decomp552123]
private theorem decomp1673100 (a : ℝ) : atom a 1673100 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (1673100:ℕ) = 2*836550 by decide, atomMul,decomp836550]
private theorem decomp1703520 (a : ℝ) : atom a 1703520 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 7 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1703520:ℕ) = 2*851760 by decide, atomMul,decomp851760]
private theorem decomp1717716 (a : ℝ) : atom a 1717716 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1717716:ℕ) = 2*858858 by decide, atomMul,decomp858858]
private theorem decomp1784640 (a : ℝ) : atom a 1784640 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1784640:ℕ) = 2*892320 by decide, atomMul,decomp892320]
private theorem decomp1806948 (a : ℝ) : atom a 1806948 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1806948:ℕ) = 2*903474 by decide, atomMul,decomp903474]
private theorem decomp1825200 (a : ℝ) : atom a 1825200 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (1825200:ℕ) = 2*912600 by decide, atomMul,decomp912600]
private theorem decomp1840410 (a : ℝ) : atom a 1840410 = atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (1840410:ℕ) = 2*920205 by decide, atomMul,decomp920205]
private theorem decomp1873872 (a : ℝ) : atom a 1873872 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 7 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1873872:ℕ) = 2*936936 by decide, atomMul,decomp936936]
private theorem decomp1963104 (a : ℝ) : atom a 1963104 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (1963104:ℕ) = 2*981552 by decide, atomMul,decomp981552]
private theorem decomp2007720 (a : ℝ) : atom a 2007720 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (2007720:ℕ) = 2*1003860 by decide, atomMul,decomp1003860]
private theorem decomp2044900 (a : ℝ) : atom a 2044900 = atom a 2 * (atom a 2 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))) := by
  rw [show (2044900:ℕ) = 2*1022450 by decide, atomMul,decomp1022450]
private theorem decomp2141568 (a : ℝ) : atom a 2141568 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13))))))))))) := by
  rw [show (2141568:ℕ) = 2*1070784 by decide, atomMul,decomp1070784]
private theorem decomp2208492 (a : ℝ) : atom a 2208492 = atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (2208492:ℕ) = 2*1104246 by decide, atomMul,decomp1104246]
private theorem decomp2230800 (a : ℝ) : atom a 2230800 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (2230800:ℕ) = 2*1115400 by decide, atomMul,decomp1115400]
private theorem decomp2409264 (a : ℝ) : atom a 2409264 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (2409264:ℕ) = 2*1204632 by decide, atomMul,decomp1204632]
private theorem decomp2453880 (a : ℝ) : atom a 2453880 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13)))))))) := by
  rw [show (2453880:ℕ) = 2*1226940 by decide, atomMul,decomp1226940]
private theorem decomp2676960 (a : ℝ) : atom a 2676960 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 5 * (atom a 11 * (atom a 13 * (atom a 13)))))))))) := by
  rw [show (2676960:ℕ) = 2*1338480 by decide, atomMul,decomp1338480]
private theorem decomp2944656 (a : ℝ) : atom a 2944656 = atom a 2 * (atom a 2 * (atom a 2 * (atom a 2 * (atom a 3 * (atom a 3 * (atom a 11 * (atom a 11 * (atom a 13 * (atom a 13))))))))) := by
  rw [show (2944656:ℕ) = 2*1472328 by decide, atomMul,decomp1472328]
theorem identity (a : ℝ) :
    132*obs 12 a - old 12 a*inc 12 a = 4*(total a rows) := by
  simp only [obs,old,inc,Study03.total,Study03.off,Fin.sum_univ_succ]
  norm_num [kernel,aaDen]
  simp only [rows,total,decomp4, decomp6, decomp8, decomp9, decomp10, decomp12, decomp14, decomp15, decomp18, decomp20, decomp21, decomp22, decomp24, decomp26, decomp28, decomp30, decomp33, decomp35, decomp36, decomp39, decomp40, decomp42, decomp44, decomp45, decomp52, decomp55, decomp56, decomp60, decomp63, decomp65, decomp66, decomp70, decomp72, decomp77, decomp78, decomp84, decomp88, decomp90, decomp91, decomp99, decomp104, decomp110, decomp117, decomp130, decomp132, decomp143, decomp156, decomp676, decomp1014, decomp1352, decomp1521, decomp1690, decomp2028, decomp2366, decomp2535, decomp2704, decomp3042, decomp3380, decomp3549, decomp3718, decomp4056, decomp4225, decomp4563, decomp4732, decomp5070, decomp5408, decomp5577, decomp5915, decomp6084, decomp6760, decomp7098, decomp7436, decomp7605, decomp8112, decomp8281, decomp8450, decomp9126, decomp9295, decomp9464, decomp10140, decomp10647, decomp10816, decomp11154, decomp11830, decomp12168, decomp12675, decomp13013, decomp13520, decomp13689, decomp14196, decomp14872, decomp15210, decomp16224, decomp16562, decomp16731, decomp16900, decomp17745, decomp18252, decomp18590, decomp18928, decomp20280, decomp20449, decomp21294, decomp21632, decomp22308, decomp22815, decomp23660, decomp24336, decomp24843, decomp25350, decomp26026, decomp27040, decomp27378, decomp27885, decomp28392, decomp29575, decomp29744, decomp30420, decomp31941, decomp32448, decomp33124, decomp33462, decomp33800, decomp35490, decomp36504, decomp37180, decomp37856, decomp38025, decomp39039, decomp40560, decomp40898, decomp41067, decomp41405, decomp42250, decomp42588, decomp43264, decomp44616, decomp45630, decomp46475, decomp47320, decomp48672, decomp49686, decomp50193, decomp50700, decomp52052, decomp53235, decomp54080, decomp54756, decomp55770, decomp56784, decomp59150, decomp59488, decomp60840, decomp61347, decomp63882, decomp64896, decomp65065, decomp66248, decomp66924, decomp67600, decomp68445, decomp70980, decomp73008, decomp74360, decomp74529, decomp75712, decomp76050, decomp78078, decomp81120, decomp81796, decomp82134, decomp82810, decomp83655, decomp84500, decomp85176, decomp88725, decomp89232, decomp91091, decomp91260, decomp92950, decomp94640, decomp95823, decomp97344, decomp99372, decomp100386, decomp101400, decomp102245, decomp104104, decomp106470, decomp108160, decomp109512, decomp111540, decomp113568, decomp114075, decomp117117, decomp118300, decomp118976, decomp121680, decomp122694, decomp124215, decomp126750, decomp127764, decomp129792, decomp130130, decomp132496, decomp133848, decomp135200, decomp136890, decomp139425, decomp141960, decomp143143, decomp146016, decomp148720, decomp149058, decomp150579, decomp151424, decomp152100, decomp156156, decomp159705, decomp162240, decomp163592, decomp164268, decomp165620, decomp167310, decomp169000, decomp170352, decomp177450, decomp178464, decomp182182, decomp182520, decomp184041, decomp185900, decomp189280, decomp191646, decomp194688, decomp195195, decomp198744, decomp200772, decomp202800, decomp204490, decomp205335, decomp207025, decomp208208, decomp212940, decomp216320, decomp219024, decomp223080, decomp223587, decomp227136, decomp228150, decomp234234, decomp236600, decomp237952, decomp243360, decomp245388, decomp248430, decomp250965, decomp253500, decomp255528, decomp260260, decomp264992, decomp266175, decomp267696, decomp270400, decomp273273, decomp273780, decomp278850, decomp283920, decomp286286, decomp287469, decomp292032, decomp295750, decomp297440, decomp298116, decomp301158, decomp302848, decomp304200, decomp306735, decomp312312, decomp319410, decomp324480, decomp325325, decomp327184, decomp328536, decomp331240, decomp334620, decomp338000, decomp340704, decomp342225, decomp351351, decomp354900, decomp356928, decomp364364, decomp365040, decomp368082, decomp371800, decomp372645, decomp378560, decomp380250, decomp383292, decomp389376, decomp390390, decomp397488, decomp401544, decomp405600, decomp408980, decomp410670, decomp414050, decomp416416, decomp418275, decomp425880, decomp429429, decomp438048, decomp446160, decomp447174, decomp451737, decomp454272, decomp455455, decomp456300, decomp464750, decomp468468, decomp473200, decomp475904, decomp479115, decomp486720, decomp490776, decomp496860, decomp501930, decomp507000, decomp511056, decomp511225, decomp520520, decomp529984, decomp532350, decomp535392, decomp540800, decomp546546, decomp547560, decomp552123, decomp557700, decomp567840, decomp572572, decomp574938, decomp584064, decomp585585, decomp591500, decomp594880, decomp596232, decomp602316, decomp608400, decomp613470, decomp624624, decomp638820, decomp648960, decomp650650, decomp654368, decomp657072, decomp662480, decomp669240, decomp670761, decomp681408, decomp684450, decomp702702, decomp709800, decomp713856, decomp715715, decomp728728, decomp730080, decomp736164, decomp743600, decomp745290, decomp752895, decomp757120, decomp760500, decomp766584, decomp780780, decomp794976, decomp803088, decomp811200, decomp817960, decomp819819, decomp821340, decomp828100, decomp832832, decomp836550, decomp851760, decomp858858, decomp876096, decomp892320, decomp894348, decomp903474, decomp908544, decomp910910, decomp912600, decomp920205, decomp929500, decomp936936, decomp946400, decomp958230, decomp973440, decomp981552, decomp993720, decomp1002001, decomp1003860, decomp1022112, decomp1022450, decomp1041040, decomp1054053, decomp1064700, decomp1070784, decomp1093092, decomp1095120, decomp1104246, decomp1115400, decomp1135680, decomp1145144, decomp1149876, decomp1168128, decomp1171170, decomp1189760, decomp1192464, decomp1204632, decomp1216800, decomp1226940, decomp1249248, decomp1277640, decomp1288287, decomp1301300, decomp1308736, decomp1314144, decomp1338480, decomp1362816, decomp1368900, decomp1405404, decomp1419600, decomp1427712, decomp1431430, decomp1460160, decomp1472328, decomp1487200, decomp1505790, decomp1533168, decomp1561560, decomp1606176, decomp1635920, decomp1642680, decomp1656369, decomp1673100, decomp1703520, decomp1717716, decomp1784640, decomp1806948, decomp1825200, decomp1840410, decomp1873872, decomp1963104, decomp2007720, decomp2044900, decomp2141568, decomp2208492, decomp2230800, decomp2409264, decomp2453880, decomp2676960, decomp2944656]
  push_cast
  ring
theorem score13 {a : ℝ} (ha : 0 < a) : 1 < nScore a 13 := by
  have ht := certified test ha
  rw [above (by decide : 4 ≤ 13) a]
  norm_num
  linarith only [identity a, ht]
#print axioms score13
end Direct13
