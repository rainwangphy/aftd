import AFTD.Prelude

/-!
# cycleSquare

Topic: graphs   Node: 91b891a0c702

Provenance: original. Related work: arXiv:2601.01234

The square of the n-cycle on ZMod n, with edges between vertices at distance 1 or 2 modulo n.
-/

/-- The square of the n-cycle C_n^2 on vertices ZMod n. -/
def cycleSquare (n : ℕ) : SimpleGraph (ZMod n) := SimpleGraph.fromRel (fun (u v : ZMod n) => u - v = 1 ∨ u - v = -1 ∨ u - v = 2 ∨ u - v = -2)
