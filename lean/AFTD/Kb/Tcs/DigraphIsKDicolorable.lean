import AFTD.Prelude

/-!
# digraph_is_k_dicolorable

Topic: graphs   Node: 8b2364163789

Provenance: formalization of a published result. Source: Neumann-Lara 1982; arXiv:2612.11938

A directed graph D is k-dicolorable if there exists a coloring of its vertices with k colors such that no monochromatic directed cycle exists.
-/

/-- A directed graph D is k-dicolorable if there is a vertex k-coloring with no monochromatic directed cycle. -/
def digraph_is_k_dicolorable {V : Type*} (D : Digraph V) (k : ℕ) : Prop := ∃ c : V → Fin k, ∀ x, ¬ Relation.TransGen (fun u v => D.Adj u v ∧ c u = c v) x x
