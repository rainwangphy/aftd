import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FashionType
import AFTD.Kb.GameTheoryEconomics.FashionPlayerUtility

/-!
# fashionProfileUtility

Topic: combinatorial_games   Node: d7d12aa34979

Provenance: formalization of a published result. Source: arXiv:2612.25267 Section 1

The utility of an action profile π in the fashion game on graph G with type function T is the minimum of the utilities of all players under π (or 0 if V is empty).
-/

/-- The utility of an action profile π in the fashion game is the minimum utility of any player. -/
noncomputable def fashionProfileUtility {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → FashionType) {k : ℕ} (π : V → Fin k) : ℤ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.min' (Finset.univ.image (fun v => fashionPlayerUtility G T π v))
      (h.image _)
  else 0
