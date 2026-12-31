import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockSink
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockMatching
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockFinish

/-!
# efx_orderly_stock_improvement

Topic: fair_division   Node: c838d1efb258

Provenance: helper lemma. OP-7, IN-3667, line 3. Partial EFX improvements at increased deletion thresholds. Compare arXiv:2102.10654, Sections 3–4, and efx_five_two_spares_safe_transfer_barrier.

With cores and stocks satisfying EfxRot.Parts, if the number of unused goods plus half the number of acyclic stocks rounded up is at least the number of agents, all agents can strictly gain in a partial EFX allocation.
-/

open Finset EfxReach EfxPriorityPool EfxRot

theorem efx_orderly_stock_improvement {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {X C L : Table n m} (P : Parts u X C L)
    (J : Finset (Fin n)) (ok : ∀ j ∈ J, orderly u X C L j)
    (many : 2 * n ≤ J.card + 1 + 2 * (spare X).card) :
    ∃ Z, pass u Z ∧ ∀ i, win u X i (Z i) := by
  obtain ⟨Y,S,f,H,size⟩ := efx_mixed_stock_matching P J ok
  exact efx_mixed_stock_finish P H (by omega)
