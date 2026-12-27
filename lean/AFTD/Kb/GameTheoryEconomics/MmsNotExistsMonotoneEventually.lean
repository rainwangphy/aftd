import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone
import AFTD.Kb.GameTheoryEconomics.MmsBadCoverAsymptotic
import AFTD.Kb.GameTheoryEconomics.MmsBadCoverNotExists
import AFTD.Kb.GameTheoryEconomics.MmsBadCover
import AFTD.Kb.GameTheoryEconomics.MmsHasBadCover

/-!
# mms_not_exists_monotone_eventually

Topic: fair_division   Node: 97d255762692

Provenance: helper lemma. step towards mms_threshold_monotone_lower_asymptotic

For all sufficiently large n, there exists some number of goods K where an MMS allocation fails to exist, ensuring the set defining μ(n) is bounded above.
-/

/-- Eventual boundedness of the monotone MMS threshold set for large n. -/
theorem mms_not_exists_monotone_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ K : ℕ, ¬ mms_exists_monotone n K := by
  obtain ⟨g,_,hbad⟩ := mms_bad_cover_asymptotic
  filter_upwards [Filter.eventually_ge_atTop 1,hbad] with n hn h
  obtain ⟨P,hP⟩ := h
  exact ⟨g n,mms_bad_cover_not_exists hn hP⟩
