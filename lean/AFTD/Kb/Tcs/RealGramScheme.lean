import AFTD.Prelude
import AFTD.Kb.Tcs.GramTarget
import AFTD.Kb.Tcs.GramWedge

/-!
# real_gram_scheme

Topic: algebraic_complexity   Node: 08a7b61be0c7

Provenance: formalization of a published result. Source: arXiv:2612.24224, Section 2.1, Lemma 4.1

For natural numbers b and g, real_gram_scheme b g asserts the existence of functions u, v : Fin g → (Fin b × Fin b → ℝ) and matrices C : Fin g → Matrix (Fin b) (Fin b) ℝ such that each C t is skew-symmetric and for all i, j : Fin b with i < j, gram_target i j equals the sum over t : Fin g of C t i j • gram_wedge (u t) (v t).
-/

/-- Existence of an exact real Gram scheme of block size b with g general products. -/
def real_gram_scheme (b g : ℕ) : Prop := open Matrix in
  ∃ (u v : Fin g → (Fin b × Fin b → ℝ)) (C : Fin g → Matrix (Fin b) (Fin b) ℝ),
    (∀ t : Fin g, (C t)ᵀ = - C t) ∧
    (∀ i j : Fin b, i < j → gram_target i j = ∑ t : Fin g, C t i j • gram_wedge (u t) (v t))
