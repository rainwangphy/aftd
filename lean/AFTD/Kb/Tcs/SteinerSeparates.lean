import AFTD.Prelude

/-!
# steiner_separates

Topic: approximation   Node: b320b70d4e55

Provenance: formalization of a published result. Source: Jain, Combinatorica 21(1):39-60 (2001)

For a type V, a finite set P : Finset (Sym2 V) of unordered pairs of vertices, and a finite subset S : Finset V, steiner_separates P S asserts that there exist vertices u, v : V such that the unordered pair s(u, v) is in P and exactly one of u or v belongs to S (either u ∈ S and v ∉ S, or u ∉ S and v ∈ S).
-/

/-- A set of vertices separates a pair set P if some pair has exactly one end in S. -/
def steiner_separates {V : Type*} (P : Finset (Sym2 V)) (S : Finset V) : Prop := ∃ u v, s(u, v) ∈ P ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S))
