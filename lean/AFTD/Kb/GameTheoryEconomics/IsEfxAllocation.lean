import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_efx_allocation

Topic: fair_division   Node: 71fa480af45b

Provenance: formalization of a published result. Source: arXiv:2612.44756 Section 2

For n agents and m indivisible goods with bundle valuations v, an allocation σ is EFX if for every pair of distinct agents i and j and every good g in j's bundle, agent i values her own bundle at least as much as j's bundle with g removed.
-/

/-- An allocation is EFX if no agent strongly envies any other agent after removing any item from the rival bundle. -/
def is_efx_allocation {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (σ : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ g ∈ bundle_of σ j, v i ((bundle_of σ j).erase g) ≤ v i (bundle_of σ i)
