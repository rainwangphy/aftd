import AFTD.Prelude
import AFTD.Kb.Tcs.KarpReducible
import AFTD.Kb.Tcs.Op75SubsetLanguage
import AFTD.Kb.Tcs.Op75CompactNetworkSubsetSum
import AFTD.Kb.Tcs.Op75CompactNetworkEncodingBound
import AFTD.Kb.Tcs.Op75SubsetEncodingInjective
import AFTD.Kb.Tcs.ReluWidth3UnitIntervalZeroLanguage
import AFTD.Kb.Tcs.Op75SubsetCompilerLinearTime
import AFTD.Kb.Tcs.Op75SubsetCompilerMachineSuffices
import AFTD.Kb.Tcs.Op75SubsetCompilerFunction

/-!
# op75_subset_language_karp_reduction

Topic: np_completeness   Node: 2085ff5c9bd0

Provenance: helper lemma. OP-75 one-pass subset-sum construction, arXiv:2610.06092; binary source encoding for a machine-level reduction.

The canonical binary subset-sum language polynomial-time many-one reduces to the width-three unit-interval zero language.
-/

theorem op75_subset_language_karp_reduction : KarpReducible Bool Bool op75_subset_language relu_width3_unit_interval_zero_language := by
  obtain ⟨_, _, M, _⟩ := op75_subset_compiler_linear_time
  exact op75_subset_compiler_machine_suffices ⟨M⟩
