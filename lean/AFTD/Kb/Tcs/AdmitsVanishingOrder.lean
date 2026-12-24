import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# admits_vanishing_order

Topic: combinatorics   Node: 8436eaf50ea0

Provenance: formalization of a published result. Source: arXiv:2612.36690, Section 1

A hypergraph F admits a t-vanishing order if there is a linear order on its vertices such that for any two edges sharing at least t vertices, every common vertex has the same number of strictly smaller elements in both edges.
-/

/-- A hypergraph admits a t-vanishing order if there exists a linear order on its vertices under which each t-set occupies the same positions in every edge containing it. -/
def admits_vanishing_order (t : ℕ) {V : Type*} (F : Finset (Finset V)) : Prop :=
  ∃ (_ : LinearOrder V), ∀ e₁ ∈ F, ∀ e₂ ∈ F, t ≤ (e₁ ∩ e₂).card →
    ∀ x ∈ e₁ ∩ e₂, (e₁.filter (· < x)).card = (e₂.filter (· < x)).card
