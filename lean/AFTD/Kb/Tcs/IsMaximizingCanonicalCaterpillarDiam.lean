import AFTD.Prelude
import AFTD.Kb.Tcs.CanonicalCaterpillarFeasibleDiams
import AFTD.Kb.Tcs.CanonicalCaterpillarCandidateFormula

/-!
# is_maximizing_canonical_caterpillar_diam

Topic: graphs   Node: 3383cee0a3ee

Provenance: formalization of a published result. Source: arXiv:2612.16448 Sec. 4.2, Theorem 4.9

For natural numbers n, Δ, and D, `is_maximizing_canonical_caterpillar_diam n Δ D` is the proposition that D belongs to `canonical_caterpillar_feasible_diams n Δ` and for every D' in `canonical_caterpillar_feasible_diams n Δ`, `canonical_caterpillar_candidate_formula n Δ D' ≤ canonical_caterpillar_candidate_formula n Δ D`.
-/

/-- Predicate that D is a maximizing diameter among feasible diameters for the candidate formula. -/
def is_maximizing_canonical_caterpillar_diam (n Δ D : ℕ) : Prop :=
  D ∈ canonical_caterpillar_feasible_diams n Δ ∧
  ∀ D' ∈ canonical_caterpillar_feasible_diams n Δ,
    canonical_caterpillar_candidate_formula n Δ D' ≤
      canonical_caterpillar_candidate_formula n Δ D
