import Dichotomy
import Later
import AYTwoCheck
import AYSmall
import AXAll
import NBridge
import Result03

/-! Prints the axioms of every result named in a LEAN line of
"GCD Atlas II: A high-exponent dichotomy for GCD-weighted triangle sums"
(manuscript/GCDAtlasII.tex). Run with `lake env lean scripts/CheckAxiomsII.lean`
after `lake build`. Each line should list only propext, Classical.choice and
Quot.sound, except the last line (see below). -/

open Pairing.Work.Growth

-- Theorems 1 and 2: the high-exponent limit and the sharp bound
#print axioms Dichotomy.axDichotomy
#print axioms Dichotomy.axPersistent
#print axioms Dichotomy.axDecay
#print axioms Dichotomy.axZeroIff
#print axioms Dichotomy.axSharp
-- Theorem 3: the uniform endpoint a ≥ 2, and all a > 0 for n ≤ 13
#print axioms Dichotomy.Two.persistentTwo
#print axioms Dichotomy.Two.Audit.locked
#print axioms Dichotomy.through13
-- Theorem 4: a later tie
#print axioms Dichotomy.axLaterTie
-- Lemmas and the open-problems remark
#print axioms Dichotomy.edgeLe
#print axioms Dichotomy.edgeEq
#print axioms Dichotomy.edgeCount
#print axioms Dichotomy.jointLimit
#print axioms Dichotomy.Two.massTest
#print axioms Dichotomy.Two.finiteMass
#print axioms AX.all21
-- Corollary 5 combines axLaterTie with Study 03 through this bridge
#print axioms Pairing.Board.nStudy03
-- Study 03's classification at a = 1. It rests on two native_decide
-- certificates, so Lean 4.37.0 also lists one axiom for each of them:
-- Study03.early_cert._native.native_decide.ax_1_1 and
-- Study03.midCert._native.native_decide.ax_1_1.
#print axioms Study03.permutationCriterion
