import AFTD.Prelude

/-!
# online_coloring_num_colors

Topic: online_algorithms   Node: d8c7161e5a54

Provenance: formalization of a published result. Source: arXiv:2612.41520 Section 1

For types α and β with decidable equality, the number of distinct colors assigned by an online coloring algorithm A : List α → β to the prefixes of a list L : List α is the cardinality of the image of the prefix coloring function fun i : Fin L.length => A (L.take (i.val + 1)) over Finset.univ.
-/

/-- The number of distinct colors assigned by an online algorithm A to the prefixes of a list L. -/
def online_coloring_num_colors {α β : Type*} [DecidableEq β] (A : List α → β) (L : List α) : ℕ := Finset.card (Finset.image (fun (i : Fin L.length) => A (L.take (i.val + 1))) Finset.univ)
