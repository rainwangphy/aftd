import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsMinor

/-!
# is_k4_minor_free

Topic: graphs   Node: 05cd75cdd5ec

Provenance: formalization of a published result. Source: arXiv:2612.46373 Sec. 1

A simple graph G is K4-minor-free if it does not contain the complete graph on 4 vertices K4 as a graph minor.
-/

/-- A graph is K4-minor-free if it does not contain the complete graph on 4 vertices as a graph minor. -/
def is_k4_minor_free {V : Type*} (G : SimpleGraph V) : Prop := ¬ simple_graph_is_minor (⊤ : SimpleGraph (Fin 4)) G
