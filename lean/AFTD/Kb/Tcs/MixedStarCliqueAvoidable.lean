import AFTD.Prelude
import AFTD.Kb.Tcs.ColoredClique

/-!
# mixed_star_clique_avoidable

Topic: combinatorics   Node: e74c3b2fefc5

Provenance: formalization of a published result. Source: arXiv:2612.04750 (Edge Deletion in Multicolor Ramsey Problems for Stars and Complete Graphs), Section 2 and Theorem 2.3: avoidance for the combined palette (A, B); a colouring avoids the star K_{1,t_i} in colour i exactly when colour i has maximum degree at most t_i - 1.

Mixed star-clique avoiding colouring of a host graph. With p : ℕ and types V, C_B implicit, the definition takes, in this order, t : Fin p → ℕ (the leaf counts of the p stars, so star colour i may have degree at most t i - 1), B : Set (ColoredClique C_B) (the forbidden coloured cliques in the separate palette C_B) and G : SimpleGraph V (the host graph), and returns a Prop: there exists an edge labeling χ : G.EdgeLabeling (Fin p ⊕ C_B) such that (1) for every i : Fin p and every vertex v : V, the set of vertices w adjacent to v in G whose edge s(v, w) has label Sum.inl i has extended cardinality (Set.encard, in ℕ∞) at most the natural number t i - 1 (truncated subtraction), and (2) for every pat ∈ B there is no injection f : Fin pat.order ↪ V such that for all x ≠ y in Fin pat.order the vertices f x and f y are adjacent in G and the edge s(f x, f y) has label Sum.inr (pat.coloring at the edge s(x, y)).
-/

def mixed_star_clique_avoidable {p : ℕ} {V C_B : Type*} (t : Fin p → ℕ)
    (B : Set (ColoredClique C_B)) (G : SimpleGraph V) : Prop :=
  ∃ χ : G.EdgeLabeling (Fin p ⊕ C_B),
    (∀ (i : Fin p) (v : V),
      Set.encard {w : V | ∃ h : G.Adj v w, χ ⟨s(v, w), h⟩ = Sum.inl i} ≤ ((t i - 1 : ℕ) : ℕ∞)) ∧
    ∀ pat ∈ B, ¬ ∃ f : Fin pat.order ↪ V,
      ∀ (x y : Fin pat.order) (hxy : x ≠ y),
        ∃ hG : G.Adj (f x) (f y),
          χ ⟨s(f x, f y), hG⟩ = Sum.inr (pat.coloring ⟨s(x, y), hxy⟩)
