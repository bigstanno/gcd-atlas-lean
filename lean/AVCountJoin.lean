import AVCountBlocks
namespace Pairing.Work.Growth
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

attribute [local irreducible] avCountLen

private theorem avCountCombine {s m t n a b c d : ℕ} (u : avCountLen s m = a)
    (v : avCountLen t n = b) (p : s+2*m=t) (q : m+n=c) (r : a+b=d) :
    avCountLen s c = d := by
  have sp (s m n : ℕ) : avCountLen s (m+n) = avCountLen s m + avCountLen (s+2*m) n := by
    unfold avCountLen
    rw [← List.range'_append,List.filter_append,List.length_append]
  rw [← q,sp,p,u,v,r]

private theorem avCntJ201 : avCountLen 829001 2167 = 326 :=
  avCountCombine avCntB201 avCntB202 rfl rfl rfl

private theorem avCntJ200 : avCountLen 825001 4167 = 623 :=
  avCountCombine avCntB200 avCntJ201 rfl rfl rfl

private theorem avCntJ199 : avCountLen 821001 6167 = 928 :=
  avCountCombine avCntB199 avCntJ200 rfl rfl rfl

private theorem avCntJ198 : avCountLen 817001 8167 = 1223 :=
  avCountCombine avCntB198 avCntJ199 rfl rfl rfl

private theorem avCntJ197 : avCountLen 813001 10167 = 1517 :=
  avCountCombine avCntB197 avCntJ198 rfl rfl rfl

private theorem avCntJ196 : avCountLen 809001 12167 = 1814 :=
  avCountCombine avCntB196 avCntJ197 rfl rfl rfl

private theorem avCntJ195 : avCountLen 805001 14167 = 2100 :=
  avCountCombine avCntB195 avCntJ196 rfl rfl rfl

private theorem avCntJ194 : avCountLen 801001 16167 = 2383 :=
  avCountCombine avCntB194 avCntJ195 rfl rfl rfl

private theorem avCntJ193 : avCountLen 797001 18167 = 2682 :=
  avCountCombine avCntB193 avCntJ194 rfl rfl rfl

private theorem avCntJ192 : avCountLen 793001 20167 = 2982 :=
  avCountCombine avCntB192 avCntJ193 rfl rfl rfl

private theorem avCntJ191 : avCountLen 789001 22167 = 3281 :=
  avCountCombine avCntB191 avCntJ192 rfl rfl rfl

private theorem avCntJ190 : avCountLen 785001 24167 = 3581 :=
  avCountCombine avCntB190 avCntJ191 rfl rfl rfl

private theorem avCntJ189 : avCountLen 781001 26167 = 3881 :=
  avCountCombine avCntB189 avCntJ190 rfl rfl rfl

private theorem avCntJ188 : avCountLen 777001 28167 = 4179 :=
  avCountCombine avCntB188 avCntJ189 rfl rfl rfl

private theorem avCntJ187 : avCountLen 773001 30167 = 4464 :=
  avCountCombine avCntB187 avCntJ188 rfl rfl rfl

private theorem avCntJ186 : avCountLen 769001 32167 = 4760 :=
  avCountCombine avCntB186 avCntJ187 rfl rfl rfl

private theorem avCntJ185 : avCountLen 765001 34167 = 5065 :=
  avCountCombine avCntB185 avCntJ186 rfl rfl rfl

private theorem avCntJ184 : avCountLen 761001 36167 = 5364 :=
  avCountCombine avCntB184 avCntJ185 rfl rfl rfl

private theorem avCntJ183 : avCountLen 757001 38167 = 5665 :=
  avCountCombine avCntB183 avCntJ184 rfl rfl rfl

private theorem avCntJ182 : avCountLen 753001 40167 = 5955 :=
  avCountCombine avCntB182 avCntJ183 rfl rfl rfl

private theorem avCntJ181 : avCountLen 749001 42167 = 6253 :=
  avCountCombine avCntB181 avCntJ182 rfl rfl rfl

private theorem avCntJ180 : avCountLen 745001 44167 = 6543 :=
  avCountCombine avCntB180 avCntJ181 rfl rfl rfl

private theorem avCntJ179 : avCountLen 741001 46167 = 6821 :=
  avCountCombine avCntB179 avCntJ180 rfl rfl rfl

private theorem avCntJ178 : avCountLen 737001 48167 = 7117 :=
  avCountCombine avCntB178 avCntJ179 rfl rfl rfl

private theorem avCntJ177 : avCountLen 733001 50167 = 7414 :=
  avCountCombine avCntB177 avCntJ178 rfl rfl rfl

private theorem avCntJ176 : avCountLen 729001 52167 = 7705 :=
  avCountCombine avCntB176 avCntJ177 rfl rfl rfl

private theorem avCntJ175 : avCountLen 725001 54167 = 8001 :=
  avCountCombine avCntB175 avCntJ176 rfl rfl rfl

private theorem avCntJ174 : avCountLen 721001 56167 = 8312 :=
  avCountCombine avCntB174 avCntJ175 rfl rfl rfl

private theorem avCntJ173 : avCountLen 717001 58167 = 8596 :=
  avCountCombine avCntB173 avCntJ174 rfl rfl rfl

private theorem avCntJ172 : avCountLen 713001 60167 = 8887 :=
  avCountCombine avCntB172 avCntJ173 rfl rfl rfl

private theorem avCntJ171 : avCountLen 709001 62167 = 9190 :=
  avCountCombine avCntB171 avCntJ172 rfl rfl rfl

private theorem avCntJ170 : avCountLen 705001 64167 = 9491 :=
  avCountCombine avCntB170 avCntJ171 rfl rfl rfl

private theorem avCntJ169 : avCountLen 701001 66167 = 9801 :=
  avCountCombine avCntB169 avCntJ170 rfl rfl rfl

private theorem avCntJ168 : avCountLen 697001 68167 = 10089 :=
  avCountCombine avCntB168 avCntJ169 rfl rfl rfl

private theorem avCntJ167 : avCountLen 693001 70167 = 10388 :=
  avCountCombine avCntB167 avCntJ168 rfl rfl rfl

private theorem avCntJ166 : avCountLen 689001 72167 = 10683 :=
  avCountCombine avCntB166 avCntJ167 rfl rfl rfl

private theorem avCntJ165 : avCountLen 685001 74167 = 10987 :=
  avCountCombine avCntB165 avCntJ166 rfl rfl rfl

private theorem avCntJ164 : avCountLen 681001 76167 = 11281 :=
  avCountCombine avCntB164 avCntJ165 rfl rfl rfl

private theorem avCntJ163 : avCountLen 677001 78167 = 11584 :=
  avCountCombine avCntB163 avCntJ164 rfl rfl rfl

private theorem avCntJ162 : avCountLen 673001 80167 = 11883 :=
  avCountCombine avCntB162 avCntJ163 rfl rfl rfl

private theorem avCntJ161 : avCountLen 669001 82167 = 12184 :=
  avCountCombine avCntB161 avCntJ162 rfl rfl rfl

private theorem avCntJ160 : avCountLen 665001 84167 = 12474 :=
  avCountCombine avCntB160 avCntJ161 rfl rfl rfl

private theorem avCntJ159 : avCountLen 661001 86167 = 12772 :=
  avCountCombine avCntB159 avCntJ160 rfl rfl rfl

private theorem avCntJ158 : avCountLen 657001 88167 = 13077 :=
  avCountCombine avCntB158 avCntJ159 rfl rfl rfl

private theorem avCntJ157 : avCountLen 653001 90167 = 13368 :=
  avCountCombine avCntB157 avCntJ158 rfl rfl rfl

private theorem avCntJ156 : avCountLen 649001 92167 = 13672 :=
  avCountCombine avCntB156 avCntJ157 rfl rfl rfl

private theorem avCntJ155 : avCountLen 645001 94167 = 13973 :=
  avCountCombine avCntB155 avCntJ156 rfl rfl rfl

private theorem avCntJ154 : avCountLen 641001 96167 = 14268 :=
  avCountCombine avCntB154 avCntJ155 rfl rfl rfl

private theorem avCntJ153 : avCountLen 637001 98167 = 14550 :=
  avCountCombine avCntB153 avCntJ154 rfl rfl rfl

private theorem avCntJ152 : avCountLen 633001 100167 = 14853 :=
  avCountCombine avCntB152 avCntJ153 rfl rfl rfl

private theorem avCntJ151 : avCountLen 629001 102167 = 15153 :=
  avCountCombine avCntB151 avCntJ152 rfl rfl rfl

private theorem avCntJ150 : avCountLen 625001 104167 = 15433 :=
  avCountCombine avCntB150 avCntJ151 rfl rfl rfl

private theorem avCntJ149 : avCountLen 621001 106167 = 15730 :=
  avCountCombine avCntB149 avCntJ150 rfl rfl rfl

private theorem avCntJ148 : avCountLen 617001 108167 = 16028 :=
  avCountCombine avCntB148 avCntJ149 rfl rfl rfl

private theorem avCntJ147 : avCountLen 613001 110167 = 16338 :=
  avCountCombine avCntB147 avCntJ148 rfl rfl rfl

private theorem avCntJ146 : avCountLen 609001 112167 = 16638 :=
  avCountCombine avCntB146 avCntJ147 rfl rfl rfl

private theorem avCntJ145 : avCountLen 605001 114167 = 16940 :=
  avCountCombine avCntB145 avCntJ146 rfl rfl rfl

private theorem avCntJ144 : avCountLen 601001 116167 = 17245 :=
  avCountCombine avCntB144 avCntJ145 rfl rfl rfl

private theorem avCntJ143 : avCountLen 597001 118167 = 17539 :=
  avCountCombine avCntB143 avCntJ144 rfl rfl rfl

private theorem avCntJ142 : avCountLen 593001 120167 = 17850 :=
  avCountCombine avCntB142 avCntJ143 rfl rfl rfl

private theorem avCntJ141 : avCountLen 589001 122167 = 18136 :=
  avCountCombine avCntB141 avCntJ142 rfl rfl rfl

private theorem avCntJ140 : avCountLen 585001 124167 = 18456 :=
  avCountCombine avCntB140 avCntJ141 rfl rfl rfl

private theorem avCntJ139 : avCountLen 581001 126167 = 18758 :=
  avCountCombine avCntB139 avCntJ140 rfl rfl rfl

private theorem avCntJ138 : avCountLen 577001 128167 = 19061 :=
  avCountCombine avCntB138 avCntJ139 rfl rfl rfl

private theorem avCntJ137 : avCountLen 573001 130167 = 19358 :=
  avCountCombine avCntB137 avCntJ138 rfl rfl rfl

private theorem avCntJ136 : avCountLen 569001 132167 = 19680 :=
  avCountCombine avCntB136 avCntJ137 rfl rfl rfl

private theorem avCntJ135 : avCountLen 565001 134167 = 19973 :=
  avCountCombine avCntB135 avCntJ136 rfl rfl rfl

private theorem avCntJ134 : avCountLen 561001 136167 = 20261 :=
  avCountCombine avCntB134 avCntJ135 rfl rfl rfl

private theorem avCntJ133 : avCountLen 557001 138167 = 20566 :=
  avCountCombine avCntB133 avCntJ134 rfl rfl rfl

private theorem avCntJ132 : avCountLen 553001 140167 = 20872 :=
  avCountCombine avCntB132 avCntJ133 rfl rfl rfl

private theorem avCntJ131 : avCountLen 549001 142167 = 21175 :=
  avCountCombine avCntB131 avCntJ132 rfl rfl rfl

private theorem avCntJ130 : avCountLen 545001 144167 = 21470 :=
  avCountCombine avCntB130 avCntJ131 rfl rfl rfl

private theorem avCntJ129 : avCountLen 541001 146167 = 21774 :=
  avCountCombine avCntB129 avCntJ130 rfl rfl rfl

private theorem avCntJ128 : avCountLen 537001 148167 = 22063 :=
  avCountCombine avCntB128 avCntJ129 rfl rfl rfl

private theorem avCntJ127 : avCountLen 533001 150167 = 22367 :=
  avCountCombine avCntB127 avCntJ128 rfl rfl rfl

private theorem avCntJ126 : avCountLen 529001 152167 = 22672 :=
  avCountCombine avCntB126 avCntJ127 rfl rfl rfl

private theorem avCntJ125 : avCountLen 525001 154167 = 22977 :=
  avCountCombine avCntB125 avCntJ126 rfl rfl rfl

private theorem avCntJ124 : avCountLen 521001 156167 = 23285 :=
  avCountCombine avCntB124 avCntJ125 rfl rfl rfl

private theorem avCntJ123 : avCountLen 517001 158167 = 23595 :=
  avCountCombine avCntB123 avCntJ124 rfl rfl rfl

private theorem avCntJ122 : avCountLen 513001 160167 = 23904 :=
  avCountCombine avCntB122 avCntJ123 rfl rfl rfl

private theorem avCntJ121 : avCountLen 509001 162167 = 24203 :=
  avCountCombine avCntB121 avCntJ122 rfl rfl rfl

private theorem avCntJ120 : avCountLen 505001 164167 = 24509 :=
  avCountCombine avCntB120 avCntJ121 rfl rfl rfl

private theorem avCntJ119 : avCountLen 501001 166167 = 24802 :=
  avCountCombine avCntB119 avCntJ120 rfl rfl rfl

private theorem avCntJ118 : avCountLen 497001 168167 = 25115 :=
  avCountCombine avCntB118 avCntJ119 rfl rfl rfl

private theorem avCntJ117 : avCountLen 493001 170167 = 25432 :=
  avCountCombine avCntB117 avCntJ118 rfl rfl rfl

private theorem avCntJ116 : avCountLen 489001 172167 = 25731 :=
  avCountCombine avCntB116 avCntJ117 rfl rfl rfl

private theorem avCntJ115 : avCountLen 485001 174167 = 26037 :=
  avCountCombine avCntB115 avCntJ116 rfl rfl rfl

private theorem avCntJ114 : avCountLen 481001 176167 = 26337 :=
  avCountCombine avCntB114 avCntJ115 rfl rfl rfl

private theorem avCntJ113 : avCountLen 477001 178167 = 26639 :=
  avCountCombine avCntB113 avCntJ114 rfl rfl rfl

private theorem avCntJ112 : avCountLen 473001 180167 = 26958 :=
  avCountCombine avCntB112 avCntJ113 rfl rfl rfl

private theorem avCntJ111 : avCountLen 469001 182167 = 27268 :=
  avCountCombine avCntB111 avCntJ112 rfl rfl rfl

private theorem avCntJ110 : avCountLen 465001 184167 = 27579 :=
  avCountCombine avCntB110 avCntJ111 rfl rfl rfl

private theorem avCntJ109 : avCountLen 461001 186167 = 27884 :=
  avCountCombine avCntB109 avCntJ110 rfl rfl rfl

private theorem avCntJ108 : avCountLen 457001 188167 = 28181 :=
  avCountCombine avCntB108 avCntJ109 rfl rfl rfl

private theorem avCntJ107 : avCountLen 453001 190167 = 28482 :=
  avCountCombine avCntB107 avCntJ108 rfl rfl rfl

private theorem avCntJ106 : avCountLen 449001 192167 = 28793 :=
  avCountCombine avCntB106 avCntJ107 rfl rfl rfl

private theorem avCntJ105 : avCountLen 445001 194167 = 29072 :=
  avCountCombine avCntB105 avCntJ106 rfl rfl rfl

private theorem avCntJ104 : avCountLen 441001 196167 = 29399 :=
  avCountCombine avCntB104 avCntJ105 rfl rfl rfl

private theorem avCntJ103 : avCountLen 437001 198167 = 29698 :=
  avCountCombine avCntB103 avCntJ104 rfl rfl rfl

private theorem avCntJ102 : avCountLen 433001 200167 = 30018 :=
  avCountCombine avCntB102 avCntJ103 rfl rfl rfl

private theorem avCntJ101 : avCountLen 429001 202167 = 30346 :=
  avCountCombine avCntB101 avCntJ102 rfl rfl rfl

private theorem avCntJ100 : avCountLen 425001 204167 = 30640 :=
  avCountCombine avCntB100 avCntJ101 rfl rfl rfl

private theorem avCntJ99 : avCountLen 421001 206167 = 30954 :=
  avCountCombine avCntB99 avCntJ100 rfl rfl rfl

private theorem avCntJ98 : avCountLen 417001 208167 = 31271 :=
  avCountCombine avCntB98 avCntJ99 rfl rfl rfl

private theorem avCntJ97 : avCountLen 413001 210167 = 31577 :=
  avCountCombine avCntB97 avCntJ98 rfl rfl rfl

private theorem avCntJ96 : avCountLen 409001 212167 = 31887 :=
  avCountCombine avCntB96 avCntJ97 rfl rfl rfl

private theorem avCntJ95 : avCountLen 405001 214167 = 32197 :=
  avCountCombine avCntB95 avCntJ96 rfl rfl rfl

private theorem avCntJ94 : avCountLen 401001 216167 = 32489 :=
  avCountCombine avCntB94 avCntJ95 rfl rfl rfl

private theorem avCntJ93 : avCountLen 397001 218167 = 32797 :=
  avCountCombine avCntB93 avCntJ94 rfl rfl rfl

private theorem avCntJ92 : avCountLen 393001 220167 = 33106 :=
  avCountCombine avCntB92 avCntJ93 rfl rfl rfl

private theorem avCntJ91 : avCountLen 389001 222167 = 33436 :=
  avCountCombine avCntB91 avCntJ92 rfl rfl rfl

private theorem avCntJ90 : avCountLen 385001 224167 = 33738 :=
  avCountCombine avCntB90 avCntJ91 rfl rfl rfl

private theorem avCntJ89 : avCountLen 381001 226167 = 34047 :=
  avCountCombine avCntB89 avCntJ90 rfl rfl rfl

private theorem avCntJ88 : avCountLen 377001 228167 = 34350 :=
  avCountCombine avCntB88 avCntJ89 rfl rfl rfl

private theorem avCntJ87 : avCountLen 373001 230167 = 34670 :=
  avCountCombine avCntB87 avCntJ88 rfl rfl rfl

private theorem avCntJ86 : avCountLen 369001 232167 = 34965 :=
  avCountCombine avCntB86 avCntJ87 rfl rfl rfl

private theorem avCntJ85 : avCountLen 365001 234167 = 35278 :=
  avCountCombine avCntB85 avCntJ86 rfl rfl rfl

private theorem avCntJ84 : avCountLen 361001 236167 = 35594 :=
  avCountCombine avCntB84 avCntJ85 rfl rfl rfl

private theorem avCntJ83 : avCountLen 357001 238167 = 35896 :=
  avCountCombine avCntB83 avCntJ84 rfl rfl rfl

private theorem avCntJ82 : avCountLen 353001 240167 = 36205 :=
  avCountCombine avCntB82 avCntJ83 rfl rfl rfl

private theorem avCntJ81 : avCountLen 349001 242167 = 36524 :=
  avCountCombine avCntB81 avCntJ82 rfl rfl rfl

private theorem avCntJ80 : avCountLen 345001 244167 = 36839 :=
  avCountCombine avCntB80 avCntJ81 rfl rfl rfl

private theorem avCntJ79 : avCountLen 341001 246167 = 37153 :=
  avCountCombine avCntB79 avCntJ80 rfl rfl rfl

private theorem avCntJ78 : avCountLen 337001 248167 = 37462 :=
  avCountCombine avCntB78 avCntJ79 rfl rfl rfl

private theorem avCntJ77 : avCountLen 333001 250167 = 37781 :=
  avCountCombine avCntB77 avCntJ78 rfl rfl rfl

private theorem avCntJ76 : avCountLen 329001 252167 = 38096 :=
  avCountCombine avCntB76 avCntJ77 rfl rfl rfl

private theorem avCntJ75 : avCountLen 325001 254167 = 38413 :=
  avCountCombine avCntB75 avCntJ76 rfl rfl rfl

private theorem avCntJ74 : avCountLen 321001 256167 = 38732 :=
  avCountCombine avCntB74 avCntJ75 rfl rfl rfl

private theorem avCntJ73 : avCountLen 317001 258167 = 39062 :=
  avCountCombine avCntB73 avCntJ74 rfl rfl rfl

private theorem avCntJ72 : avCountLen 313001 260167 = 39385 :=
  avCountCombine avCntB72 avCntJ73 rfl rfl rfl

private theorem avCntJ71 : avCountLen 309001 262167 = 39699 :=
  avCountCombine avCntB71 avCntJ72 rfl rfl rfl

private theorem avCntJ70 : avCountLen 305001 264167 = 40010 :=
  avCountCombine avCntB70 avCntJ71 rfl rfl rfl

private theorem avCntJ69 : avCountLen 301001 266167 = 40337 :=
  avCountCombine avCntB69 avCntJ70 rfl rfl rfl

private theorem avCntJ68 : avCountLen 297001 268167 = 40646 :=
  avCountCombine avCntB68 avCntJ69 rfl rfl rfl

private theorem avCntJ67 : avCountLen 293001 270167 = 40956 :=
  avCountCombine avCntB67 avCntJ68 rfl rfl rfl

private theorem avCntJ66 : avCountLen 289001 272167 = 41280 :=
  avCountCombine avCntB66 avCntJ67 rfl rfl rfl

private theorem avCntJ65 : avCountLen 285001 274167 = 41576 :=
  avCountCombine avCntB65 avCntJ66 rfl rfl rfl

private theorem avCntJ64 : avCountLen 281001 276167 = 41900 :=
  avCountCombine avCntB64 avCntJ65 rfl rfl rfl

private theorem avCntJ63 : avCountLen 277001 278167 = 42215 :=
  avCountCombine avCntB63 avCntJ64 rfl rfl rfl

private theorem avCntJ62 : avCountLen 273001 280167 = 42532 :=
  avCountCombine avCntB62 avCntJ63 rfl rfl rfl

private theorem avCntJ61 : avCountLen 269001 282167 = 42855 :=
  avCountCombine avCntB61 avCntJ62 rfl rfl rfl

private theorem avCntJ60 : avCountLen 265001 284167 = 43189 :=
  avCountCombine avCntB60 avCntJ61 rfl rfl rfl

private theorem avCntJ59 : avCountLen 261001 286167 = 43505 :=
  avCountCombine avCntB59 avCntJ60 rfl rfl rfl

private theorem avCntJ58 : avCountLen 257001 288167 = 43822 :=
  avCountCombine avCntB58 avCntJ59 rfl rfl rfl

private theorem avCntJ57 : avCountLen 253001 290167 = 44138 :=
  avCountCombine avCntB57 avCntJ58 rfl rfl rfl

private theorem avCntJ56 : avCountLen 249001 292167 = 44455 :=
  avCountCombine avCntB56 avCntJ57 rfl rfl rfl

private theorem avCntJ55 : avCountLen 245001 294167 = 44786 :=
  avCountCombine avCntB55 avCntJ56 rfl rfl rfl

private theorem avCntJ54 : avCountLen 241001 296167 = 45118 :=
  avCountCombine avCntB54 avCntJ55 rfl rfl rfl

private theorem avCntJ53 : avCountLen 237001 298167 = 45437 :=
  avCountCombine avCntB53 avCntJ54 rfl rfl rfl

private theorem avCntJ52 : avCountLen 233001 300167 = 45744 :=
  avCountCombine avCntB52 avCntJ53 rfl rfl rfl

private theorem avCntJ51 : avCountLen 229001 302167 = 46070 :=
  avCountCombine avCntB51 avCntJ52 rfl rfl rfl

private theorem avCntJ50 : avCountLen 225001 304167 = 46399 :=
  avCountCombine avCntB50 avCntJ51 rfl rfl rfl

private theorem avCntJ49 : avCountLen 221001 306167 = 46723 :=
  avCountCombine avCntB49 avCntJ50 rfl rfl rfl

private theorem avCntJ48 : avCountLen 217001 308167 = 47056 :=
  avCountCombine avCntB48 avCntJ49 rfl rfl rfl

private theorem avCntJ47 : avCountLen 213001 310167 = 47373 :=
  avCountCombine avCntB47 avCntJ48 rfl rfl rfl

private theorem avCntJ46 : avCountLen 209001 312167 = 47700 :=
  avCountCombine avCntB46 avCntJ47 rfl rfl rfl

private theorem avCntJ45 : avCountLen 205001 314167 = 48038 :=
  avCountCombine avCntB45 avCntJ46 rfl rfl rfl

private theorem avCntJ44 : avCountLen 201001 316167 = 48358 :=
  avCountCombine avCntB44 avCntJ45 rfl rfl rfl

private theorem avCntJ43 : avCountLen 197001 318167 = 48685 :=
  avCountCombine avCntB43 avCntJ44 rfl rfl rfl

private theorem avCntJ42 : avCountLen 193001 320167 = 49004 :=
  avCountCombine avCntB42 avCntJ43 rfl rfl rfl

private theorem avCntJ41 : avCountLen 189001 322167 = 49337 :=
  avCountCombine avCntB41 avCntJ42 rfl rfl rfl

private theorem avCntJ40 : avCountLen 185001 324167 = 49674 :=
  avCountCombine avCntB40 avCntJ41 rfl rfl rfl

private theorem avCntJ39 : avCountLen 181001 326167 = 50006 :=
  avCountCombine avCntB39 avCntJ40 rfl rfl rfl

private theorem avCntJ38 : avCountLen 177001 328167 = 50333 :=
  avCountCombine avCntB38 avCntJ39 rfl rfl rfl

private theorem avCntJ37 : avCountLen 173001 330167 = 50665 :=
  avCountCombine avCntB37 avCntJ38 rfl rfl rfl

private theorem avCntJ36 : avCountLen 169001 332167 = 51009 :=
  avCountCombine avCntB36 avCntJ37 rfl rfl rfl

private theorem avCntJ35 : avCountLen 165001 334167 = 51326 :=
  avCountCombine avCntB35 avCntJ36 rfl rfl rfl

private theorem avCntJ34 : avCountLen 161001 336167 = 51651 :=
  avCountCombine avCntB34 avCntJ35 rfl rfl rfl

private theorem avCntJ33 : avCountLen 157001 338167 = 51986 :=
  avCountCombine avCntB33 avCntJ34 rfl rfl rfl

private theorem avCntJ32 : avCountLen 153001 340167 = 52308 :=
  avCountCombine avCntB32 avCntJ33 rfl rfl rfl

private theorem avCntJ31 : avCountLen 149001 342167 = 52662 :=
  avCountCombine avCntB31 avCntJ32 rfl rfl rfl

private theorem avCntJ30 : avCountLen 145001 344167 = 52997 :=
  avCountCombine avCntB30 avCntJ31 rfl rfl rfl

private theorem avCntJ29 : avCountLen 141001 346167 = 53322 :=
  avCountCombine avCntB29 avCntJ30 rfl rfl rfl

private theorem avCntJ28 : avCountLen 137001 348167 = 53658 :=
  avCountCombine avCntB28 avCntJ29 rfl rfl rfl

private theorem avCntJ27 : avCountLen 133001 350167 = 54005 :=
  avCountCombine avCntB27 avCntJ28 rfl rfl rfl

private theorem avCntJ26 : avCountLen 129001 352167 = 54343 :=
  avCountCombine avCntB26 avCntJ27 rfl rfl rfl

private theorem avCntJ25 : avCountLen 125001 354167 = 54685 :=
  avCountCombine avCntB25 avCntJ26 rfl rfl rfl

private theorem avCntJ24 : avCountLen 121001 356167 = 55030 :=
  avCountCombine avCntB24 avCntJ25 rfl rfl rfl

private theorem avCntJ23 : avCountLen 117001 358167 = 55374 :=
  avCountCombine avCntB23 avCntJ24 rfl rfl rfl

private theorem avCntJ22 : avCountLen 113001 360167 = 55718 :=
  avCountCombine avCntB22 avCntJ23 rfl rfl rfl

private theorem avCntJ21 : avCountLen 109001 362167 = 56054 :=
  avCountCombine avCntB21 avCntJ22 rfl rfl rfl

private theorem avCntJ20 : avCountLen 105001 364167 = 56395 :=
  avCountCombine avCntB20 avCntJ21 rfl rfl rfl

private theorem avCntJ19 : avCountLen 101001 366167 = 56746 :=
  avCountCombine avCntB19 avCntJ20 rfl rfl rfl

private theorem avCntJ18 : avCountLen 97001 368167 = 57083 :=
  avCountCombine avCntB18 avCntJ19 rfl rfl rfl

private theorem avCntJ17 : avCountLen 93001 370167 = 57435 :=
  avCountCombine avCntB17 avCntJ18 rfl rfl rfl

private theorem avCntJ16 : avCountLen 89001 372167 = 57800 :=
  avCountCombine avCntB16 avCntJ17 rfl rfl rfl

private theorem avCntJ15 : avCountLen 85001 374167 = 58142 :=
  avCountCombine avCntB15 avCntJ16 rfl rfl rfl

private theorem avCntJ14 : avCountLen 81001 376167 = 58494 :=
  avCountCombine avCntB14 avCntJ15 rfl rfl rfl

private theorem avCntJ13 : avCountLen 77001 378167 = 58852 :=
  avCountCombine avCntB13 avCntJ14 rfl rfl rfl

private theorem avCntJ12 : avCountLen 73001 380167 = 59201 :=
  avCountCombine avCntB12 avCntJ13 rfl rfl rfl

private theorem avCntJ11 : avCountLen 69001 382167 = 59565 :=
  avCountCombine avCntB11 avCntJ12 rfl rfl rfl

private theorem avCntJ10 : avCountLen 65001 384167 = 59926 :=
  avCountCombine avCntB10 avCntJ11 rfl rfl rfl

private theorem avCntJ9 : avCountLen 61001 386167 = 60274 :=
  avCountCombine avCntB9 avCntJ10 rfl rfl rfl

private theorem avCntJ8 : avCountLen 57001 388167 = 60637 :=
  avCountCombine avCntB8 avCntJ9 rfl rfl rfl

private theorem avCntJ7 : avCountLen 53001 390167 = 61011 :=
  avCountCombine avCntB7 avCntJ8 rfl rfl rfl

private theorem avCntJ6 : avCountLen 49001 392167 = 61384 :=
  avCountCombine avCntB6 avCntJ7 rfl rfl rfl

private theorem avCntJ5 : avCountLen 45001 394167 = 61744 :=
  avCountCombine avCntB5 avCntJ6 rfl rfl rfl

private theorem avCntJ4 : avCountLen 41001 396167 = 62128 :=
  avCountCombine avCntB4 avCntJ5 rfl rfl rfl

private theorem avCntJ3 : avCountLen 37001 398167 = 62496 :=
  avCountCombine avCntB3 avCntJ4 rfl rfl rfl

private theorem avCntJ2 : avCountLen 33001 400167 = 62881 :=
  avCountCombine avCntB2 avCntJ3 rfl rfl rfl

private theorem avCntJ1 : avCountLen 29001 402167 = 63266 :=
  avCountCombine avCntB1 avCntJ2 rfl rfl rfl

theorem avCountLength : avCountLen 25001 404167 = 63657 :=
  avCountCombine avCntB0 avCntJ1 rfl rfl rfl

#print axioms avCountLength
end Pairing.Work.Growth
