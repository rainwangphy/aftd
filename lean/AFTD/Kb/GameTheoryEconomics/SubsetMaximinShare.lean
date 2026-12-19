import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subset_maximin_share

Topic: fair_division   Node: 364fe744716c

Provenance: formalization of a published result. Source: scout/2612-28336-epistemic-pairwise-maximin-share-four-agents-and-beyond.md:337

The maximin share of a subset of goods S among k parts: the maximum, over all partitions of S into k parts, of the minimum part's value.
-/

/-- Maximin share of a subset S of goods among k parts. -/
noncomputable def subset_maximin_share {m : ℕ} (v : Finset (Fin m) → ℝ) (k : ℕ)
    (S : Finset (Fin m)) : ℝ :=
  ⨆ P : Fin m → Fin k, ⨅ j : Fin k, v (S ∩ bundle_of P j)
