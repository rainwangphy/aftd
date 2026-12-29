import AFTD.Prelude

/-!
# matching_retention_power_difference

Topic: combinatorics   Node: 8ccf7ad46537

Provenance: helper lemma. IN-3377, OP-4566. Tests an intermediate inequality for disjoint powers with blockers toward arXiv:1801.05471 Conjecture 3. Experiments 91710 and 91715.

There is a graph of rank two on five sites where supermodularity of the first power gap fails. The gap counts winning masks X such that every edge A in X leaves a top outside X minus A, less twice the number of tops. Its values on the full ground, after deleting either leaf numbered 2 or 3, and after deleting both are 1, 1, 1, 0.
-/

set_option maxHeartbeats 600000
namespace Retain.LayerFailure
open Finset

abbrev G := Finset (Fin 5)
def edges : Finset G := {{0,1},{0,2},{0,3},{1,4}}

def wins (X : G) : Prop := ∃ A ∈ edges, A ⊆ X
instance decWins (X : G) : Decidable (wins X) := by unfold wins; infer_instance

def twice (X : G) : Prop := ∃ A ∈ edges, A ⊆ X ∧ wins (X \ A)
instance decTwice (X : G) : Decidable (twice X) := by unfold twice; infer_instance

def gap (U : G) : ℤ :=
  ((U.powerset.filter fun X => wins X ∧
    ∀ A ∈ edges, A ⊆ X → twice (U \ (X \ A))).card : ℤ)
    - 2 * ((U.powerset.filter twice).card : ℤ)

end Retain.LayerFailure

open Finset Retain.LayerFailure in
/-- There is a graph of rank two on five sites where supermodularity of the first power gap fails. The gap counts winning masks X such that every edge A in X leaves a top outside X minus A, less twice the number of tops. Its values on the full ground, after deleting either leaf numbered 2 or 3, and after deleting both are 1, 1, 1, 0. -/
theorem matching_retention_power_difference :
    (∀ A ∈ edges, A.card = 2) ∧ twice univ ∧
    gap (univ.erase 2) = 1 ∧ gap (univ.erase 3) = 1 ∧
    gap univ = 1 ∧ gap ((univ.erase 2).erase 3) = 0 ∧
    gap univ + gap ((univ.erase 2).erase 3) < gap (univ.erase 2) + gap (univ.erase 3) := by
  decide +kernel
