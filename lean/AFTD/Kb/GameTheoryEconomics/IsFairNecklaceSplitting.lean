import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_fair_necklace_splitting

Topic: fair_division   Node: 283a477fbf0f

Provenance: formalization of a published result. Source: arXiv:2612.09956 Definition 1.1

A splitting σ : Fin n → Fin t of an open necklace is fair with respect to a bead colouring if every bundle contains the same number of beads of each colour.
-/

/-- A t-splitting of an open necklace is fair if every bundle contains the same number of beads of each colour. -/
def is_fair_necklace_splitting {n t : ℕ} {α : Type*} [DecidableEq α]
    (color : Fin n → α) (σ : Fin n → Fin t) : Prop := ∀ (j₁ j₂ : Fin t) (c : α),
    ((bundle_of σ j₁).filter (fun i => color i = c)).card =
    ((bundle_of σ j₂).filter (fun i => color i = c)).card
