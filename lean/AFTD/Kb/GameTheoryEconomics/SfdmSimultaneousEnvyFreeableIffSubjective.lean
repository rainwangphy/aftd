import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsSimultaneousEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.SfdmMarketEnvyFreeableAlways
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# sfdm_simultaneous_envy_freeable_iff_subjective

Topic: fair_division   Node: d1335a45fc9e

Provenance: helper lemma. arXiv:2612.47109 Thm. 7

For any natural numbers m and n, an allocation A : Fin m → Fin n in subsidized fair division with market values is simultaneously envy-freeable with respect to additive subjective valuations v and additive market valuation c if and only if it is envy-freeable under subjective valuations.
-/

/-- Simultaneous envy-freeability in SFDM is equivalent to subjective envy-freeability. -/
theorem sfdm_simultaneous_envy_freeable_iff_subjective {m n : ℕ}
    (v : Fin n → Fin m → ℝ) (c : Fin m → ℝ) (A : Fin m → Fin n) :
    is_simultaneous_envy_freeable v c A ↔
      allocation_is_envy_freeable (fun i => additive_valuation (v i)) A := by
  simp [is_simultaneous_envy_freeable, sfdm_market_envy_freeable_always]
