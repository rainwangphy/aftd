import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_reefx_allocation

Topic: fair_division   Node: 0b489b5ece5a

Provenance: formalization of a published result. Source: Karami and Seddighin, Reverse Epistemic EFX Allocations Exist for Monotone Valuations, arXiv:2612.44756, Definition 2.

For n agents, m indivisible goods and real bundle valuations v, a complete allocation σ is reverse epistemic EFX if for every agent r there exists a complete allocation Y (depending on r) preserving r's original bundle, in which every other agent i weakly prefers her own Y bundle to r's original bundle with any one good g removed, including goods of zero marginal value. Bundles may be empty.
-/

def is_reefx_allocation {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (σ : Fin m → Fin n) : Prop :=
  ∀ r : Fin n, ∃ Y : Fin m → Fin n, bundle_of Y r = bundle_of σ r ∧
    ∀ i : Fin n, i ≠ r → ∀ g ∈ bundle_of σ r, v i ((bundle_of σ r).erase g) ≤ v i (bundle_of Y i)
