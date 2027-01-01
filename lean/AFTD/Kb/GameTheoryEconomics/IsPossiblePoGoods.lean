import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_possible_po_goods

Topic: fair_division   Node: 2e9f135c8887

Provenance: formalization of a published result. Source: arXiv:2612.50046 Section 2

Given goods Fin m, agents Fin n, a utility matrix u : Fin n → Fin m → ℝ, and an allocation σ : Fin m → Fin n, σ satisfies possible Pareto optimality if there does not exist an allocation τ : Fin m → Fin n such that for every agent i and good g, the number of goods in i's bundle under τ with utility at least u i g is at least that under σ, with strict inequality for some agent i and good g.
-/

/-- Possible Pareto optimality via the counting criterion. -/
def is_possible_po_goods {m n : ℕ} (u : Fin n → Fin m → ℝ) (σ : Fin m → Fin n) : Prop :=
  ¬ ∃ τ : Fin m → Fin n,
    (∀ (i : Fin n) (g : Fin m),
      ((bundle_of σ i).filter (fun g' => u i g ≤ u i g')).card ≤
        ((bundle_of τ i).filter (fun g' => u i g ≤ u i g')).card) ∧
    (∃ (i : Fin n) (g : Fin m),
      ((bundle_of σ i).filter (fun g' => u i g ≤ u i g')).card <
        ((bundle_of τ i).filter (fun g' => u i g ≤ u i g')).card)
