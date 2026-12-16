import AFTD.Prelude
import AFTD.Kb.Tcs.RealGramScheme

/-!
# minimal_gram_general_products

Topic: algebraic_complexity   Node: 398d79b17101

Provenance: formalization of a published result. Source: arXiv:2612.24224, Section 4

For natural numbers b and g, minimal_gram_general_products b g asserts that real_gram_scheme b g holds and for all g' < g, real_gram_scheme b g' does not hold.
-/

/-- The minimal number of general products in an exact real Gram scheme of block size b is g. -/
def minimal_gram_general_products (b g : ℕ) : Prop := real_gram_scheme b g ∧ ∀ g' < g, ¬ real_gram_scheme b g'
