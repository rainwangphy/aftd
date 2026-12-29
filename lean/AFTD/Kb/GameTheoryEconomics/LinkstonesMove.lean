import AFTD.Prelude

/-!
# linkstones_move

Topic: combinatorial_games   Node: 780d0c9d425f

Provenance: formalization of a published result. Source: arXiv:2612.31793 Sec. 2 & Sec. 5 -- A New Combinatorial Game, LinkStones: Definition and Properties

Given a type V with decidable equality, a simple graph G on V, and two finite subsets S, S' : Finset V, a transition linkstones_move G S S' is a legal move in LinkStones if either S = ∅ and S' = {v} for some v : V, or S is nonempty (S.Nonempty), S is a strict subset of S' (S ⊂ S'), and for every vertex u ∈ S' \ S, there exists some s ∈ S such that G.Adj s u.
-/

/-- Legal moves in LinkStones: opening move occupies a singleton vertex, subsequent moves add a nonempty set of unoccupied vertices adjacent to already occupied ones. -/
def linkstones_move {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S S' : Finset V) : Prop := (S = ∅ ∧ ∃ v : V, S' = {v}) ∨
  (S.Nonempty ∧ S ⊂ S' ∧ ∀ u ∈ S' \ S, ∃ s ∈ S, G.Adj s u)
