import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentInDegree

/-!
# regular_subtournament_sets

Topic: combinatorics   Node: b243d8962844

Provenance: formalization of a published result. Source: Sikora and Kuc, arXiv:2612.14000v3, Section 4, the nonempty sets inducing regular tournaments.

For a digraph T on a finite type V with decidable equality, form the finset of nonempty subsets X of V for which every vertex v in X satisfies twice its in-degree within X plus one equals |X|. In a tournament these are exactly the nonempty regular subtournaments.
-/

open scoped Classical in
noncomputable def regular_subtournament_sets {V : Type*} [Fintype V] [DecidableEq V]
    (T : Digraph V) : Finset (Finset V) :=
  Finset.univ.powerset.filter (fun X => X.Nonempty ∧
    ∀ v ∈ X, 2 * tournament_in_degree T X v + 1 = X.card)
