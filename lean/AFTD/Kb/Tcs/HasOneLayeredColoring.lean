import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# has_one_layered_coloring

Topic: combinatorics   Node: 9aa1ca56d85e

Provenance: formalization of a published result. Source: arXiv:2612.36690, Section 2

A 4-uniform hypergraph F admits a 1-layered coloring if there exists a linear order on its vertices, a layer function, and a coloring of vertex pairs such that the order respects layers, each edge has only its last vertex in its highest layer, edges with the same highest layer have identical layer and color patterns, and in each edge the pairs meeting the highest layer have distinct colors.
-/

/-- A 4-uniform hypergraph admits a 1-layered coloring witnessing zero codegree Turán density if its vertices can be ordered and layered such that edges have identical patterns within highest layers and distinct colors on pairs meeting the highest layer. -/
def has_one_layered_coloring {V : Type*} (F : Finset (Finset V)) : Prop :=
  ∃ (_ : LinearOrder V) (layer : V → ℕ) (color : Sym2 V → ℕ),
    (∀ u v : V, layer u < layer v → u < v) ∧
    (∀ e ∈ F, ∃ (v : Fin 4 → V),
      StrictMono v ∧ e = Finset.image v Finset.univ ∧
      layer (v 0) ≤ layer (v 1) ∧ layer (v 1) ≤ layer (v 2) ∧ layer (v 2) < layer (v 3)) ∧
    (∀ e₁ ∈ F, ∀ e₂ ∈ F,
      ∀ (v₁ v₂ : Fin 4 → V),
        (StrictMono v₁ ∧ e₁ = Finset.image v₁ Finset.univ) →
        (StrictMono v₂ ∧ e₂ = Finset.image v₂ Finset.univ) →
        layer (v₁ 3) = layer (v₂ 3) →
          (∀ i : Fin 4, layer (v₁ i) = layer (v₂ i)) ∧
          (∀ i j : Fin 4, color s(v₁ i, v₁ j) = color s(v₂ i, v₂ j))) ∧
    (∀ e ∈ F, ∀ (v : Fin 4 → V),
      (StrictMono v ∧ e = Finset.image v Finset.univ) →
        color s(v 0, v 3) ≠ color s(v 1, v 3) ∧
        color s(v 0, v 3) ≠ color s(v 2, v 3) ∧
        color s(v 1, v 3) ≠ color s(v 2, v 3))
