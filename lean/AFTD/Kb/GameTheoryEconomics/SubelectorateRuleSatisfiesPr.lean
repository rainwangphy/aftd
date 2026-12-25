import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubelectoratePerfectRepresentation

/-!
# subelectorate_rule_satisfies_pr

Topic: social_choice   Node: e049e2ed3432

Provenance: formalization of a published result. Source: arXiv:2612.37812, Definition 6

An approval-based committee rule R satisfies perfect representation for approval profile A : Fin 12 → Finset (Fin 4) if for every subelectorate S and committee size k, whenever there exists a committee providing perfect representation for S at size k under profile A, every winning committee W ∈ R S k provides perfect representation for S at size k.
-/

/-- An ABC rule satisfies perfect representation if on every subelectorate where a perfectly representing committee exists, every winning committee provides perfect representation. -/
def subelectorate_rule_satisfies_pr
    (R : Finset (Fin 12) → ℕ → Finset (Finset (Fin 4))) (A : Fin 12 → Finset (Fin 4)) : Prop :=
  ∀ (S : Finset (Fin 12)) (k : ℕ),
    (∃ W, subelectorate_perfect_representation A S k W) →
    ∀ W ∈ R S k, subelectorate_perfect_representation A S k W
