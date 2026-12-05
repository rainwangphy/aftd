import AFTD.Prelude
import AFTD.Kb.Tcs.AbmLabelledBoundaryEncode
import AFTD.Kb.Tcs.AbmIsMonotone
import AFTD.Kb.Tcs.AbmBoundary
import AFTD.Kb.Tcs.ClosestAbmDecision

/-!
# closest_abm_language

Topic: combinatorics   Node: 5e45ab632c1b

Provenance: formalization of a published result. Source: arXiv:2612.03877 (Monotone Boolean functions with antichain boundary), Sec. 7 (closing question: determine the complexity of finding an ABM function closest to a given monotone function, f given by a listing of its boundary B(f) as in Proposition 7.3). This is the decision version (is there an ABM g at distance at most k?) over the encoding abm_labelled_boundary_encode; the paper conjectures no answer, so the language is a definition, not a statement. The second part of the question (minimum |B(g)| for ABM g with B(g) inside the extended boundary exB(f)) is not formalized here.

The language closest_abm_language of Bool words w for which there exist n : ℕ, a Boolean function f : (Fin n → Bool) → Bool, a list pts : List ((Fin n → Bool) × Bool) and k : ℕ such that abm_is_monotone f, pts.Nodup, for all x and b the pair (x, b) belongs to pts iff x ∈ abm_boundary f and f x = b (pts lists the boundary of f, each point with its value), abm_labelled_boundary_encode n pts k = w, and closest_abm_decision f k holds.
-/

/-- The decision language of the closest-ABM problem: encoded instances (monotone f given by its labelled boundary, bound k) with an ABM function within distance k of f. -/
def closest_abm_language : Language Bool :=
  {w | ∃ (n : ℕ) (f : (Fin n → Bool) → Bool) (pts : List ((Fin n → Bool) × Bool)) (k : ℕ),
    abm_is_monotone f ∧ pts.Nodup ∧
    (∀ x b, (x, b) ∈ pts ↔ x ∈ abm_boundary f ∧ f x = b) ∧
    abm_labelled_boundary_encode n pts k = w ∧ closest_abm_decision f k}
