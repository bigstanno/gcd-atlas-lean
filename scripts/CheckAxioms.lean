import AWCoverage
import AVSSharp
import AUConstant
import ASMaximum
import AUPhase
import AVBURate
import AVBExact
import CrossingSolution

/-! Prints the axioms of every result named in a LEAN line of the manuscript,
plus the bridge from the raw definition of the score.
Run with `lake env lean scripts/CheckAxioms.lean` after `lake build`. -/

open Pairing.Work.Growth

#print axioms Study03.uniform
#print axioms aeScoreIff
#print axioms afJSum
#print axioms afPositiveIff
#print axioms auhCopy
#print axioms adOrder
#print axioms auEightScale
#print axioms auMinimum
#print axioms zLegHalf
#print axioms auMass
#print axioms avsX
#print axioms auBalance
#print axioms avsLayer
#print axioms avsOldMass
#print axioms avsOld
#print axioms avsLegs
#print axioms avsV
#print axioms avsScoreAt
#print axioms avsSignAt
#print axioms avsLogEstimate
#print axioms avsAt
#print axioms avsTransfer
#print axioms avsAccurate
#print axioms avsSharp
#print axioms auLaw
#print axioms auIdentify
#print axioms zPairDec
#print axioms zSix
#print axioms zConvex
#print axioms zSingle
#print axioms zEdgeHalf
#print axioms asHalfLeg
#print axioms atjHalfPair
#print axioms atShape
#print axioms anExact
#print axioms anCompare
#print axioms asdGain
#print axioms asdShort
#print axioms asdWideShort
#print axioms aswWitness
#print axioms asMaximum
#print axioms avlCov
#print axioms avlExp
#print axioms avlNear
#print axioms avlHarmonic
#print axioms avlCost
#print axioms awmBand
#print axioms awmRate
#print axioms awmLow
#print axioms asdMix
#print axioms awlRow
#print axioms awlSeven
#print axioms avtTail
#print axioms awlScore
#print axioms awlBand
#print axioms awlMiddle
#print axioms awuHigh
#print axioms awuLeft
#print axioms awuRight
#print axioms attObs
#print axioms awoEndpoints
#print axioms awoRows
#print axioms awoLarge
#print axioms awoCore
#print axioms avlLow
#print axioms avmMiddle
#print axioms avuUpper
#print axioms avxContrast
#print axioms aucUpTo
#print axioms aeGapIff
#print axioms zEvery
#print axioms atBelow
#print axioms awShape
#print axioms awFixedIff
#print axioms aucFirst
#print axioms aucPending
#print axioms avCoverage
#print axioms awGlobalIff
#print axioms auBelow
#print axioms auCritical
#print axioms auBoundary
#print axioms auhGap
#print axioms auAbove
#print axioms auShare
#print axioms avbExpansion
#print axioms avbSeries
#print axioms avbFZeta
#print axioms avbAProduct
#print axioms avbFactor
#print axioms avbClosedShares
#print axioms avbLogGap
#print axioms avbuUpper
#print axioms avbuMixed
#print axioms avbuApproach
#print axioms avbuShareRate
#print axioms avbuScaleLimit
#print axioms avlQuarter
#print axioms avlBand
#print axioms avmBand

#print axioms PrimeAtlas.Spec.rawObs_eq_atObs
#print axioms PrimeAtlas.Spec.rawScore_eq_nScore
#print axioms PrimeAtlas.Spec.spec_atShape
#print axioms PrimeAtlas.Spec.spec_atUnique
#print axioms PrimeAtlas.Spec.spec_atEscape
#print axioms PrimeAtlas.Spec.spec_asWide
#print axioms PrimeAtlas.Spec.spec_asLarge
#print axioms PrimeAtlas.Spec.spec_auLaw
#print axioms PrimeAtlas.Spec.spec_auIdentify
#print axioms PrimeAtlas.Spec.spec_avsSharp
#print axioms PrimeAtlas.Spec.spec_avShape
#print axioms PrimeAtlas.Spec.spec_avUnique
#print axioms PrimeAtlas.Spec.spec_awShape
#print axioms PrimeAtlas.Spec.spec_awUnique
#print axioms PrimeAtlas.Spec.spec_auCritical
#print axioms PrimeAtlas.Spec.spec_auBelow
#print axioms PrimeAtlas.Spec.spec_auBoundary
#print axioms PrimeAtlas.Spec.spec_auAbove
#print axioms PrimeAtlas.Spec.spec_auShare
#print axioms PrimeAtlas.Spec.spec_avbCoexistence
#print axioms PrimeAtlas.Spec.spec_avbuShareRate
#print axioms PrimeAtlas.Spec.spec_aoqUpTo114
#print axioms PrimeAtlas.Spec.spec_atFiniteIff
#print axioms PrimeAtlas.Spec.spec_aucUpTo
#print axioms PrimeAtlas.Spec.spec_aucFiniteIff
