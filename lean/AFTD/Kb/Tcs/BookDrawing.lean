import AFTD.Prelude

/-!
# BookDrawing

Topic: graphs   Node: a2e45d0a4424

Provenance: formalization of a published result. Source: arXiv:2612.44632 Sec. 1.1

A k-page book drawing of the complete graph K_n is an assignment of each edge in the edge set of K_n to one of k pages in Fin k.
-/

/-- A k-page book drawing of K_n, given by assigning each edge of the complete graph on Fin n to a page in Fin k. -/
def BookDrawing (n k : ℕ) : Type := (SimpleGraph.completeGraph (Fin n)).edgeFinset → Fin k
