import AFTD.Prelude

/-!
# cliqueChainGraph

Topic: graphs   Node: eda44011fa61

Provenance: formalization of a published result. Source: arXiv:2612.04413 Sec. 6, lines 295, 312

The chain graph P^{[r]}_k consists of a chain of k cliques of size r sharing consecutive cut-vertices, with no other intersections or adjacencies.
-/

/-- The chain graph P^[r]_k of k cliques of order r sharing consecutive cut-vertices. -/
def cliqueChainGraph (k r : ℕ) : SimpleGraph (Fin (k * (r - 1) + 1)) where
  Adj u v := u ≠ v ∧ ∃ i : Fin k,
    i.val * (r - 1) ≤ u.val ∧ u.val ≤ (i.val + 1) * (r - 1) ∧
    i.val * (r - 1) ≤ v.val ∧ v.val ≤ (i.val + 1) * (r - 1)
  symm := ⟨fun _ _ ⟨hne, i, hu1, hu2, hv1, hv2⟩ => ⟨hne.symm, i, hv1, hv2, hu1, hu2⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
