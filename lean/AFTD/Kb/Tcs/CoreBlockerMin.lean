import AFTD.Prelude
import AFTD.Kb.Tcs.CoreGraph
import AFTD.Kb.Tcs.GraphColorSets
import AFTD.Kb.Tcs.IsBlockerCover

/-!
# core_blocker_min

Topic: graphs   Node: 29d16bc33862

Provenance: formalization of a published result. Source: scout/2612-46422-fractional-blocker-bounds-and-the-ohba-number-of-k-3-b.md:405

For a natural number t, the minimum core blocker number core_blocker_min t is the infimum of the cardinalities of families of (t + 2)-element sets of natural numbers that form a blocker cover of graph_color_sets (core_graph t) L, over all list assignments L : (Fin t ⊕ Fin 3) → Finset ℕ on core_graph t such that each list has cardinality t + 2.
-/

/-- The minimum blocker cover number κ_t over exact-(t+2) list assignments on core_graph t. -/
noncomputable def core_blocker_min (t : ℕ) : ℕ :=
  sInf { n : ℕ | ∃ (L : (Fin t ⊕ Fin 3) → Finset ℕ),
    (∀ v, (L v).card = t + 2) ∧
    ∃ 𝒟 : Finset (Finset ℕ), is_blocker_cover (t + 2) (graph_color_sets (core_graph t) L) 𝒟 ∧ 𝒟.card = n }
