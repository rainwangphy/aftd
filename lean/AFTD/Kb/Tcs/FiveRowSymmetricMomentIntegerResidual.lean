import AFTD.Prelude
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks1
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks2
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks3
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks4
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks5
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks6
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks7
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks8
import AFTD.Kb.Tcs.FiveRowCertificateCorrections
import AFTD.Kb.Tcs.TransversalSymmetricSupportCertificateBound
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound
import AFTD.Kb.Tcs.FiveRowCertificateCovers

/-!
# five_row_symmetric_moment_integer_residual

Topic: combinatorics   Node: 7a65470d9f3c

Provenance: helper lemma. Minimal-transversal support polynomials in arXiv:2612.00371v1, Theorem 7.11 and Conjecture 8.2.

The displayed five-row monomial expansion agrees with the 183 correction moves and objective, and grouping its nonzero contributions gives a total negative residual of 138 in scale ten million.
-/

set_option maxRecDepth 24576
set_option maxHeartbeats 5000000
namespace FiveListSymmetricCertificate
open SymmetricSupportBound TransversalMoments Finset
def allRaw : WForm := raw0 ++ raw1 ++ raw2 ++ raw3 ++ raw4 ++ raw5 ++ raw6 ++ raw7 ++ raw8 ++ raw9 ++ raw10 ++ raw11 ++ raw12 ++ raw13 ++ raw14 ++ raw15 ++ raw16 ++ raw17 ++ raw18 ++ raw19 ++ raw20 ++ raw21 ++ raw22 ++ raw23 ++ raw24 ++ raw25 ++ raw26 ++ raw27 ++ raw28 ++ raw29 ++ raw30 ++ raw31 ++ raw32 ++ raw33 ++ raw34 ++ raw35 ++ raw36 ++ raw37 ++ raw38 ++ raw39 ++ raw40 ++ raw41 ++ raw42 ++ raw43 ++ raw44 ++ raw45 ++ raw46 ++ raw47 ++ raw48 ++ raw49 ++ raw50 ++ raw51 ++ raw52 ++ raw53 ++ raw54 ++ raw55 ++ raw56 ++ raw57 ++ raw58
def allHints : List Hint := hint0 ++ hint1 ++ hint2 ++ hint3 ++ hint4 ++ hint5 ++ hint6 ++ hint7 ++ hint8 ++ hint9 ++ hint10 ++ hint11 ++ hint12 ++ hint13 ++ hint14 ++ hint15 ++ hint16 ++ hint17 ++ hint18 ++ hint19 ++ hint20 ++ hint21 ++ hint22 ++ hint23 ++ hint24 ++ hint25 ++ hint26 ++ hint27 ++ hint28 ++ hint29 ++ hint30 ++ hint31 ++ hint32 ++ hint33 ++ hint34 ++ hint35 ++ hint36 ++ hint37 ++ hint38 ++ hint39 ++ hint40 ++ hint41 ++ hint42 ++ hint43 ++ hint44 ++ hint45 ++ hint46 ++ hint47 ++ hint48 ++ hint49 ++ hint50 ++ hint51 ++ hint52 ++ hint53 ++ hint54 ++ hint55 ++ hint56 ++ hint57 ++ hint58
end FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset

theorem five_row_symmetric_moment_integer_residual :
    (bias covers 10000000 4001000 ++ moves.flatMap (move rows) = allRaw) ∧ (negativeMass (clean (project allRaw allHints)) = (-138)) := by constructor <;> decide
