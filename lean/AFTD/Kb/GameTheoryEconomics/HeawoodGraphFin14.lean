import AFTD.Prelude

/-!
# heawood_graph_fin14

Topic: combinatorial_games   Node: 69f6c1f9458f

Provenance: formalization of a published result. Source: arXiv:2611.38026 (The Heawood graph and the indicated domination game), Section 1: the Heawood graph (the point-line incidence graph of the Fano plane), here in its standard Hamiltonian-cycle-with-chords presentation (LCF notation [5,-5]^7).

The Heawood graph as a simple graph on Fin 14: vertices i and j are adjacent exactly when i = j + 1, or j = i + 1, or j.val % 2 = 0 and i = j + 5, or i.val % 2 = 0 and j = i + 5, with addition in Fin 14 (modulo 14). This is the 14-cycle 0, 1, ..., 13 together with a chord from each even vertex i to i + 5; it is cubic, bipartite and has girth 6.
-/

def heawood_graph_fin14 : SimpleGraph (Fin 14) := { Adj := fun i j => i = j + 1 ∨ j = i + 1 ∨ (j.val % 2 = 0 ∧ i = j + 5) ∨ (i.val % 2 = 0 ∧ j = i + 5), symm := ⟨by decide⟩, loopless := ⟨by decide⟩ }
