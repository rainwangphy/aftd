import AFTD.Prelude
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet

/-!
# alternating_transitive_count

Topic: combinatorics   Node: a9d12bf83179

Provenance: formalization of a published result. Source: arXiv:2612.14000 Sec. 1.4, A parity identity for tournaments and the inducibility of carousels

For a finite vertex type V with decidable equality, a directed graph T on V, a 2-colouring c : V → Bool, and a natural number m, alternating_transitive_count T c m is the cardinality of the finset of all m-element subsets of V that are alternating transitive sets (filtering the powerset of size m).
-/

open scoped Classical in
/-- The number of alternating transitive m-sets in a 2-coloured tournament. -/
noncomputable def alternating_transitive_count {V : Type*} [Fintype V] [DecidableEq V]
    (T : Digraph V) (c : V → Bool) (m : ℕ) : ℕ :=
  ((Finset.univ.powersetCard m).filter (fun X => is_alternating_transitive_set T c m X)).card
