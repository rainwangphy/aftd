import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FashionType
import AFTD.Kb.GameTheoryEconomics.FashionProfileUtility

/-!
# fashionGameUtility

Topic: combinatorial_games   Node: 32b6918cb393

Provenance: formalization of a published result. Source: arXiv:2612.25267 Section 1

The utility of a fashion game instance (G, T, k) is the maximum over all action profiles π with k actions of the utility of π (or 0 if no action profiles exist).
-/

/-- The utility of the fashion game instance (G, T, k) is the maximum profile utility over all action profiles π : V → Fin k. -/
noncomputable def fashionGameUtility {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → FashionType) (k : ℕ) : ℤ :=
  if h : (Finset.univ : Finset (V → Fin k)).Nonempty then
    Finset.max' (Finset.univ.image (fun π : V → Fin k => fashionProfileUtility G T π))
      (h.image _)
  else 0
