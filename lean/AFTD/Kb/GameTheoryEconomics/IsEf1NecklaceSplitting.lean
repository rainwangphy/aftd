import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_ef1_necklace_splitting

Topic: fair_division   Node: 3e483b4e3001

Provenance: formalization of a published result. Source: arXiv:2612.09956 Definition 1.1

A splitting σ : Fin n → Fin t of an open necklace is envy-free up to one bead (EF1) with respect to a valuation v if for all bundles i and j, either bundle i has at least as much total value as bundle j, or there is some bead in bundle j whose removal leaves bundle j with total value at most that of bundle i.
-/

/-- A t-splitting of an open necklace is EF1 with respect to a valuation if every agent either does not envy another or stops envying after removing some bead from the other agent's bundle. -/
def is_ef1_necklace_splitting {n t : ℕ} (v : Fin n → ℝ) (σ : Fin n → Fin t) : Prop := ∀ (i j : Fin t),
    (∑ x ∈ bundle_of σ j, v x ≤ ∑ x ∈ bundle_of σ i, v x) ∨
      ∃ g ∈ bundle_of σ j, ∑ x ∈ (bundle_of σ j).erase g, v x ≤ ∑ x ∈ bundle_of σ i, v x
