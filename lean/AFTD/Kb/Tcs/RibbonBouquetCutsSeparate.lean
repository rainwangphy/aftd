import AFTD.Prelude

/-!
# ribbon_bouquet_cuts_separate

Topic: graphs   Node: 6448101263e9

Provenance: formalization of a published result. Source: arXiv:2612.07362, Excluded Minors for Pseudo-Orientable Ribbon Graphs, Definition 2.1 & Section 3

For a function w : Fin (2 * n) → Fin n, two cut positions i, j : Fin (2 * n + 1), and an edge e : Fin n, ribbon_bouquet_cuts_separate w i j e asserts that the cardinality of the set of indices k : Fin (2 * n) satisfying min i.val j.val ≤ k.val and k.val < max i.val j.val and w k = e is equal to 1.
-/

/-- Cuts at gap indices i and j separate the ends of edge e if exactly one end of e lies on the arc between them. -/
def ribbon_bouquet_cuts_separate {n : ℕ} (w : Fin (2 * n) → Fin n) (i j : Fin (2 * n + 1)) (e : Fin n) : Prop := (Finset.univ.filter (fun k : Fin (2 * n) =>
    min i.val j.val ≤ k.val ∧ k.val < max i.val j.val ∧ w k = e)).card = 1
