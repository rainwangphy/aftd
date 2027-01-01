import AFTD.Prelude

/-!
# is_hamilton_path_tournament_design

Topic: combinatorics   Node: 869170adef9f

Provenance: formalization of a published result. Source: scout/2612-48446-existence-of-skew-starters-in-cyclic-groups.md:1734

An array A of size v by 2v - 1 whose entries are unordered pairs of vertices from V = ZMod v × Fin 2 is a Hamilton path tournament design if: every entry is a pair of distinct elements; every unordered pair of distinct elements of V occurs in exactly one cell; each column is a partition of V into v pairs (every vertex belongs to a unique pair in that column); and the pairs in each row form the edge set of a Hamilton path on V (the consecutive pairs of an injective sequence visiting all 2v vertices).
-/

/-- A v by 2v-1 array of unordered pairs from ZMod v × Fin 2 is a Hamilton path tournament design if every cell is a pair of distinct elements, every unordered pair of distinct elements occurs in a unique cell, each column partitions the vertices, and each row forms the edge set of a Hamilton path. -/
def is_hamilton_path_tournament_design (v : ℕ)
    (A : Fin v → Fin (2 * v - 1) → Sym2 (ZMod v × Fin 2)) : Prop :=
  (∀ r c, ¬ (A r c).IsDiag) ∧
  (∀ p : Sym2 (ZMod v × Fin 2), ¬ p.IsDiag → ∃! cell : Fin v × Fin (2 * v - 1), A cell.1 cell.2 = p) ∧
  (∀ c : Fin (2 * v - 1), ∀ x : ZMod v × Fin 2, ∃! r : Fin v, x ∈ A r c) ∧
  (∀ r : Fin v, ∃ p : Fin (2 * v) → ZMod v × Fin 2,
    Function.Injective p ∧
    Finset.univ.image (fun c : Fin (2 * v - 1) => A r c) =
    Finset.univ.image (fun i : Fin (2 * v - 1) => s(p ⟨i.val, by omega⟩, p ⟨i.val + 1, by omega⟩)))
