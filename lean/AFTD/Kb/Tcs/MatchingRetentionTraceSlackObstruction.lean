import AFTD.Prelude

/-!
# matching_retention_trace_slack_obstruction

Topic: combinatorics   Node: ed50585dc4df

Provenance: helper lemma. OP-4566, discarded attempt to strengthen Lemma 6 of arXiv:1801.05471 in the three-point argument. Related samples 86670 and 86682.

For three families F,A,B on three points, F can be intersecting and contained after upward closure in both of the others, with no three disjoint representatives, while the reflected intersection count for A and B is less than their disjoint occurrence count plus the overlap between the two disjoint occurrences with F.
-/

namespace Retain.Trace
open Finset

abbrev has (F : Finset (Finset (Fin 3))) (X : Finset (Fin 3)) : Prop :=
  ∃ a ∈ F, a ⊆ X

def split (F G : Finset (Finset (Fin 3))) :=
  (univ : Finset (Fin 3)).powerset.filter fun X =>
    ∃ a ∈ F, ∃ b ∈ G, a ⊆ X ∧ b ⊆ X ∧ Disjoint a b

def reflected (F G : Finset (Finset (Fin 3))) :=
  (univ : Finset (Fin 3)).powerset.filter fun X => has F X ∧ has G (univ \ X)

end Retain.Trace

open Finset Retain.Trace in
theorem matching_retention_trace_slack_obstruction :
    ∃ F A B : Finset (Finset (Fin 3)),
      (∀ a ∈ F, ∀ b ∈ F, ¬ Disjoint a b) ∧
      (∀ e ∈ F, has A e ∧ has B e) ∧
      (∀ a ∈ F, ∀ b ∈ A, ∀ c ∈ B, ¬ (Disjoint a b ∧ Disjoint a c ∧ Disjoint b c)) ∧
      (reflected A B).card < (Retain.Trace.split A B).card +
        (Retain.Trace.split F A ∩ Retain.Trace.split F B).card := by
  refine ⟨{{0,2},{1,2}}, {{0},{1,2}}, {{1},{0,2}}, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel
