import AFTD.Prelude
import AFTD.Kb.Tcs.IsRHuedColoring

/-!
# r_hued_reconfiguration_graph

Topic: graphs   Node: 6085555981aa

Provenance: formalization of a published result. Source: arXiv:2612.46373, Section 1

The (k,r)-coloring reconfiguration graph R_k^r(G) has all (k,r)-colorings of G as its vertices, where two colorings are adjacent if and only if they differ at exactly one vertex of G.
-/

/-- The (k,r)-coloring reconfiguration graph R_k^r(G) has (k,r)-colorings as vertices, adjacent if they differ at exactly one vertex. -/
def r_hued_reconfiguration_graph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k r : ℕ) : SimpleGraph { c : G.Coloring (Fin k) // is_r_hued_coloring G r c } where
  Adj c₁ c₂ := ∃! v : V, (c₁.val : V → Fin k) v ≠ (c₂.val : V → Fin k) v
  symm := ⟨fun _ _ ⟨v, hv, huniq⟩ => ⟨v, ne_comm.mp hv, fun u hu => huniq u (ne_comm.mp hu)⟩⟩
  loopless := ⟨fun _ ⟨_, hv, _⟩ => hv rfl⟩
