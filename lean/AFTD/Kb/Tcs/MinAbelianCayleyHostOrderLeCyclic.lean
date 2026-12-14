import AFTD.Prelude
import AFTD.Kb.Tcs.IsAbelianCayleyHost
import AFTD.Kb.Tcs.MinAbelianCayleyHostOrder
import AFTD.Kb.Tcs.MinCyclicCayleyHostOrder

/-!
# min_abelian_cayley_host_order_le_cyclic

Topic: graphs   Node: 4a1666909359

Provenance: formalization of a published result. Source: arXiv:2611.38607 Section 1

For any simple graph G that admits a positive-order cyclic Cayley host, the minimum order of an abelian Cayley host is at most the minimum order of a cyclic Cayley host: eta(G) <= eta_cyc(G).
-/

/-- The minimum order of an abelian Cayley host is bounded above by the minimum cyclic host order whenever a cyclic host exists. -/
theorem min_abelian_cayley_host_order_le_cyclic {V : Type*} (G : SimpleGraph V) (h : ∃ N, 0 < N ∧ is_abelian_cayley_host G (ZMod N)) : min_abelian_cayley_host_order G ≤ min_cyclic_cayley_host_order G := by
  have h_nonempty : { N : ℕ | 0 < N ∧ is_abelian_cayley_host G (ZMod N) }.Nonempty := h
  have h_mem := Nat.sInf_mem h_nonempty
  have : NeZero (min_cyclic_cayley_host_order G) := NeZero.of_pos h_mem.1
  have h_card : ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A), Fintype.card A = min_cyclic_cayley_host_order G ∧ is_abelian_cayley_host G A := by
    refine ⟨ZMod (min_cyclic_cayley_host_order G), inferInstance, inferInstance, ?_, h_mem.2⟩
    exact ZMod.card (min_cyclic_cayley_host_order G)
  exact Nat.sInf_le h_card
