import AFTD.Prelude

/-!
# LegalCopMove

Topic: combinatorial_games   Node: ebfafb721192

Provenance: formalization of a published result. Source: arXiv:2612.35905, Section 1 & Section 2

In the game of Cops and Robbers, a list of cop positions C' is a legal simultaneous move from C if each cop remains in place or moves to an adjacent vertex.
-/

/-- Simultaneous legal moves for a list of cops: each cop stays or moves to an adjacent vertex. -/
inductive LegalCopMove {V : Type*} (G : SimpleGraph V) : List V → List V → Prop where
  | nil : LegalCopMove G [] []
  | cons {c c' : V} {cs cs' : List V} :
      (c' = c ∨ G.Adj c c') → LegalCopMove G cs cs' → LegalCopMove G (c :: cs) (c' :: cs')
