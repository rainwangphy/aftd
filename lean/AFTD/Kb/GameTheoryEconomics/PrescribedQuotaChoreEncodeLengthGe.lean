import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PrescribedQuotaChoreEncode
import AFTD.Kb.GameTheoryEconomics.PrescribedQuotaChoreInstance
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.Tcs.ReluEncodeRat

/-!
# prescribed_quota_chore_encode_length_ge

Topic: fair_division   Node: 4212949b2c2f

Provenance: helper lemma. Sanity check for the encoding used to state OP-2763 (arXiv:2612.00556, Sec. 8): a bound polynomial in the encoded length is at least polynomial in n + m.

For every instance I : PrescribedQuotaChoreInstance, the word prescribed_quota_chore_encode I has length at least I.n + I.m + 2.
-/

theorem prescribed_quota_chore_encode_length_ge (I : PrescribedQuotaChoreInstance) :
    I.n + I.m + 2 ≤ (prescribed_quota_chore_encode I).length := by
  simp [prescribed_quota_chore_encode]
  omega
