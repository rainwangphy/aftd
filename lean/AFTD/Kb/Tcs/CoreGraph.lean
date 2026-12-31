import AFTD.Prelude

/-!
# core_graph

Topic: graphs   Node: 19e05ddfb697

Provenance: formalization of a published result. Source: arXiv:2612.46422 Section 2.2

The core graph Q_{t+2} = K_t ∨ compl(K_3) has vertex set Fin t ⊕ Fin 3, with edges between all pairs of vertices except distinct pairs among the three independent vertices in Fin 3.
-/

/-- The core graph Q_{t+2} = K_t ∨ compl(K_3) on Fin t ⊕ Fin 3. -/
def core_graph (t : ℕ) : SimpleGraph (Fin t ⊕ Fin 3) where
  Adj u v := u ≠ v ∧ ¬(∃ i j : Fin 3, u = Sum.inr i ∧ v = Sum.inr j)
  symm := Std.Symm.mk (fun _ _ ⟨hne, hnot⟩ => ⟨hne.symm, fun ⟨i, j, hi, hj⟩ => hnot ⟨j, i, hj, hi⟩⟩)
  loopless := Std.Irrefl.mk (fun _ ⟨hne, _⟩ => hne rfl)
