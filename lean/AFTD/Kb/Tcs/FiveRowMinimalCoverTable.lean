import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalSymmetricSupportCertificateBound
import AFTD.Kb.Tcs.FiveRowCertificateCovers
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound
import AFTD.Kb.Tcs.AdmissibleFiveRowSupportProfile

/-!
# five_row_minimal_cover_table

Topic: combinatorics   Node: 75b8555b9f6a

Provenance: helper lemma. Minimal-transversal support polynomials in arXiv:2612.00371v1, Theorem 7.11 and Conjecture 8.2.

The five rows enumerate their normalized supports without repetition. The table of distinct selected support families consists entirely of inclusion-minimal covers of all five rows.
-/

set_option maxRecDepth 24576
set_option maxHeartbeats 6000000
namespace FiveListSymmetricCertificate
open SymmetricSupportBound TransversalMoments Finset


end FiveListSymmetricCertificate

open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset

theorem five_row_minimal_cover_table :
    (∀ r∈rows, ∃ i : Fin 5, (r.map desc).toFinset = classes.filter (fun S => i∈S)) ∧
    (∀ r∈rows, (r.map desc).Nodup) ∧
    ((covers.map (selected desc)).Nodup) ∧
    (∀ t∈covers, (t.map desc).Nodup ∧ erasureTest univ (selected desc t)=true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
