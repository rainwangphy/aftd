import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PbAuxVal
import AFTD.Kb.GameTheoryEconomics.PbHighCount
import AFTD.Kb.GameTheoryEconomics.PbLowCount

/-!
# pb_is_price_certificate

Topic: fair_division   Node: 39cae8647ac6

Provenance: formalization of a published result. Source: arXiv:2612.48002 Definition 2

Given a finite type G with decidable equality and n agents indexed by Fin n, a price vector p : Fin n → ℝ and level z : ℝ form a price certificate for allocation X : Fin n → Finset G under valuations v : Fin n → G → ℝ and ratios r : Fin n → ℝ if: 0 ≤ z, 1 ≤ p i ≤ r i for all i, each good g ∈ X i achieves the maximum auxiliary value at i (∀ j, pb_aux_val v r p j g ≤ pb_aux_val v r p i g), p i < r i implies (pb_low_count v r X i : ℝ) < p i for all i, z ≤ (pb_high_count v r X i : ℝ) * p i + (pb_low_count v r X i : ℝ) for all i, ((pb_high_count v r X i : ℝ) - 1) * p i ≤ z for all i, and whenever 0 < pb_low_count v r X i, (pb_high_count v r X i : ℝ) * p i + (pb_low_count v r X i : ℝ) - 1 ≤ z.
-/

open Classical in
/-- A price certificate for an allocation X under personalized bivalued valuations. -/
def pb_is_price_certificate {n : ℕ} {G : Type*} [DecidableEq G] [Fintype G]
    (v : Fin n → G → ℝ) (r : Fin n → ℝ) (X : Fin n → Finset G)
    (p : Fin n → ℝ) (z : ℝ) : Prop := 0 ≤ z ∧
  (∀ i, 1 ≤ p i ∧ p i ≤ r i) ∧
  (∀ i, ∀ g ∈ X i, ∀ j, pb_aux_val v r p j g ≤ pb_aux_val v r p i g) ∧
  (∀ i, p i < r i → (pb_low_count v r X i : ℝ) < p i) ∧
  (∀ i, z ≤ (pb_high_count v r X i : ℝ) * p i + (pb_low_count v r X i : ℝ)) ∧
  (∀ i, ((pb_high_count v r X i : ℝ) - 1) * p i ≤ z) ∧
  (∀ i, 0 < pb_low_count v r X i →
    (pb_high_count v r X i : ℝ) * p i + (pb_low_count v r X i : ℝ) - 1 ≤ z)
