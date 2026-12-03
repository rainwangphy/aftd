import AFTD.Prelude
import AFTD.Kb.Tcs.PerfectCodeCardEqDominationNumber
import AFTD.Kb.Tcs.SimpleGraphDominationNumber
import AFTD.Kb.Tcs.IsPerfectCode

/-!
# perfect_codes_card_eq

Topic: graphs   Node: 60e212bedc80

Provenance: formalization of a published result. Source: arXiv:2611.41121 Corollary 3 (Maximum Edge Repair Costs of Perfect Codes in Graphs)

All perfect codes of a finite simple graph have the same cardinality.
-/

/-- All perfect codes of a finite simple graph have the same cardinality. -/
theorem perfect_codes_card_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C₁ C₂ : Finset V)
    (hC₁ : is_perfect_code G (C₁ : Set V)) (hC₂ : is_perfect_code G (C₂ : Set V)) :
    C₁.card = C₂.card := by
  rw [perfect_code_card_eq_domination_number G C₁ hC₁,
      perfect_code_card_eq_domination_number G C₂ hC₂]
