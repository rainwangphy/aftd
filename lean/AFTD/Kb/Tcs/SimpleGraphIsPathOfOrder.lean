import AFTD.Prelude

/-!
# simple_graph_is_path_of_order

Topic: graphs   Node: f2b6e7518e3b

Provenance: formalization of a published result. Source: arXiv:2612.24859 Sec. 1

A map p : Fin m → V is a simple path of order m in G if p is injective and consecutive vertices p(i) and p(i+1) are adjacent in G.
-/

/-- A path of order m in a simple graph is an injective map from Fin m with adjacent consecutive vertices. -/
def simple_graph_is_path_of_order {V : Type*} (G : SimpleGraph V) (m : ℕ) (p : Fin m → V) : Prop :=
  Function.Injective p ∧ ∀ (i : ℕ) (hi : i + 1 < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)
