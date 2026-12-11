import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTransitiveCount

/-!
# alternating_transitive_density

Topic: combinatorics   Node: 36d18976658c

Provenance: formalization of a published result. Source: arXiv:2612.14000 Sec. 7, A parity identity for tournaments and the inducibility of carousels

For a finite vertex type V with decidable equality, a directed graph T on V, a 2-colouring c : V → Bool, and a natural number m, alternating_transitive_density T c m is the real ratio of alternating_transitive_count T c m to the binomial coefficient of the cardinality of V choose m.
-/

/-- The density of alternating transitive m-sets in a 2-coloured tournament. -/
noncomputable def alternating_transitive_density {V : Type*} [Fintype V] [DecidableEq V]
    (T : Digraph V) (c : V → Bool) (m : ℕ) : ℝ :=
  (alternating_transitive_count T c m : ℝ) / (Nat.choose (Fintype.card V) m : ℝ)
