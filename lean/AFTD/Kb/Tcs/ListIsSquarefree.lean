import AFTD.Prelude
import AFTD.Kb.Tcs.ListHasSquareOfPeriod

/-!
# list_is_squarefree

Topic: combinatorics   Node: 760613370578

Provenance: helper lemma. step towards formula_fragments_len_two_avoidability_index_atleast_three

A finite list $u$ is squarefree if it contains no square factor of any period: no $m \ge 1$ such that $u$ has a square of period $m$.
-/

/-- A finite word is squarefree if no factor of it is a square xx with x nonempty. -/
def list_is_squarefree {α : Type*} (u : List α) : Prop := ∀ m : ℕ, ¬ list_has_square_of_period u m
