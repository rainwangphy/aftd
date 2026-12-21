import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FashionType

/-!
# fashionPlayerUtility

Topic: combinatorial_games   Node: 7d8e1162a54c

Provenance: formalization of a published result. Source: arXiv:2612.25267 Section 1

In the fashion game on a graph G with type function T and action profile π into k actions, the utility of player v is the number of agreeing neighbors minus disagreeing neighbors if v is a conformist, and the reverse if v is a rebel.
-/

/-- The utility of player v under action profile π in the fashion game on graph G with type function T. -/
def fashionPlayerUtility {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → FashionType) {k : ℕ} (π : V → Fin k) (v : V) : ℤ :=
  let same := ((G.neighborFinset v).filter (fun w => π w = π v)).card
  let diff := ((G.neighborFinset v).filter (fun w => π w ≠ π v)).card
  match T v with
  | .conformist => (same : ℤ) - (diff : ℤ)
  | .rebel => (diff : ℤ) - (same : ℤ)
