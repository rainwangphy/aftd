import AFTD.Prelude

/-!
# rooted_tree_density

Topic: combinatorics   Node: 357b9a7c29fd

Provenance: formalization of a published result. Source: scout/2612-34985-a-leaf-condition-for-the-bukh-conlon-conjecture.md:300

The density of a rooted tree (T, R) on a finite vertex set is the number of edges e(T) divided by the number of non-root vertices |V(T) \ R|.
-/

open Classical in
/-- The density of a rooted tree (T, R) is the number of edges of T divided by the number of non-root vertices. -/
noncomputable def rooted_tree_density {α : Type*} [Fintype α]
    (T : SimpleGraph α) (R : Finset α) : ℚ := (T.edgeFinset.card : ℚ) / (Finset.univ \ R).card
