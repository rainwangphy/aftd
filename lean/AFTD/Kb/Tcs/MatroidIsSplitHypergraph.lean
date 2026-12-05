import AFTD.Prelude

/-!
# matroid_is_split_hypergraph

Topic: combinatorics   Node: 18e067fdab56

Provenance: formalization of a published result. Source: arXiv:2612.05473 (Exchange distance of basis sequences in split matroids), Section 2: split matroids via Proposition 1(b) (at most one connected component is non-uniform, all others uniform) and Proposition 2 (connected split matroids are elementary split), with the hypergraph description (1) and conditions (H1), (H2) of elementary split matroids. Lean uses this component description as the definition.

For a type α and a matroid M : Matroid α, matroid_is_split_hypergraph M holds iff M.Finite and there exist p : ℕ and P : Fin (p + 1) → Set α such that: (a) P i ⊆ M.E for every i; (b) Disjoint (P i) (P j) whenever i ≠ j; (c) the union ⋃ i, P i equals M.E; (d) for every B ⊆ M.E, M.IsBase B ↔ ∀ i, (M.restrict (P i)).IsBase (B ∩ P i) (M is the direct sum of its restrictions to the parts); (e) the restriction to P 0 is an elementary split matroid given by hyperedges: there exist r₀ m : ℕ, H : Fin m → Set α and rH : Fin m → ℕ with r₀ ≤ (P 0).ncard, H l ⊆ P 0 for every l, (H l ∩ H l').ncard + r₀ ≤ rH l + rH l' whenever l ≠ l' (condition (H1)), r₀ ≤ (P 0 \ H l).ncard + rH l for every l (condition (H2)), and for every B ⊆ P 0, (M.restrict (P 0)).IsBase B ↔ B.ncard = r₀ ∧ ∀ l, (B ∩ H l).ncard ≤ rH l; (f) for every i : Fin (p + 1) with i ≠ 0 the restriction to P i is uniform: there is t : ℕ with t ≤ (P i).ncard such that for every B ⊆ P i, (M.restrict (P i)).IsBase B ↔ B.ncard = t. By Propositions 1(b) and 2 of arXiv:2612.05473 these are exactly the split matroids.
-/

def matroid_is_split_hypergraph {α : Type*} (M : Matroid α) : Prop :=
  M.Finite ∧
  ∃ (p : ℕ) (P : Fin (p + 1) → Set α),
    (∀ i, P i ⊆ M.E) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = M.E ∧
    (∀ B ⊆ M.E, M.IsBase B ↔ ∀ i, (M.restrict (P i)).IsBase (B ∩ P i)) ∧
    (∃ (r₀ m : ℕ) (H : Fin m → Set α) (rH : Fin m → ℕ),
      r₀ ≤ (P 0).ncard ∧
      (∀ l, H l ⊆ P 0) ∧
      (∀ l l', l ≠ l' → (H l ∩ H l').ncard + r₀ ≤ rH l + rH l') ∧
      (∀ l, r₀ ≤ (P 0 \ H l).ncard + rH l) ∧
      ∀ B ⊆ P 0, (M.restrict (P 0)).IsBase B ↔ B.ncard = r₀ ∧ ∀ l, (B ∩ H l).ncard ≤ rH l) ∧
    ∀ i : Fin (p + 1), i ≠ 0 → ∃ t ≤ (P i).ncard,
      ∀ B ⊆ P i, (M.restrict (P i)).IsBase B ↔ B.ncard = t
