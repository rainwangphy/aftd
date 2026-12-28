import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_assignment

Topic: combinatorics   Node: 59872e9e360a

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Ordered reassignment approach to the insertion condition.

A nondecreasing assignment of n cyclic labels to m ordered points, allowing repeated and unused points, with open affine halfspaces of empty common intersection that contain all points assigned their own label.
-/

/-- A nondecreasing assignment of n cyclic labels to m ordered points, allowing repeated and unused points, with open affine halfspaces of empty common intersection that contain all points assigned their own label. -/
def alternating_tverberg_assignment {d m n : ℕ} (r : ℕ) (p : Fin m → Fin d → ℝ)
    (a : Fin n → Fin m) : Prop :=
  Monotone a ∧ ∃ (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ),
    (∀ x : Fin d → ℝ, ∃ i, L i x ≤ b i) ∧
    ∀ (k : Fin n) (i : Fin r), k.val % r = i.val → b i < L i (p (a k))
