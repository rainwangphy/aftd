import AFTD.Prelude

/-!
# categorical_triangle_power

Topic: graphs   Node: 0e6016d36dcc

Provenance: formalization of a published result. Source: arXiv:2612.30951, '3-Colorability of Graphs of Diameter 2 in Quasi-Polynomial Time via PAC List Learning', Section 4

The categorical power graph of the triangle with index set (Fin k → Fin 3): vertices are functions from (Fin k → Fin 3) to Fin 3, with two vertices adjacent if and only if they are distinct and differ at every coordinate.
-/

/-- The categorical power graph of the triangle on coordinates Fin k → Fin 3. -/
def categorical_triangle_power (k : ℕ) : SimpleGraph ((Fin k → Fin 3) → Fin 3) where
  Adj u v := u ≠ v ∧ ∀ f, u f ≠ v f
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun f => (h.2 f).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
