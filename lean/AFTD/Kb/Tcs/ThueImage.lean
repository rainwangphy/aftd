import AFTD.Prelude

/-!
# thue_image

Topic: combinatorics   Node: 6682041002f8

Provenance: helper lemma. step towards formula_fragments_len_two_avoidability_index_atleast_three

The ternary squarefree-preserving morphism $\mu$ on the alphabet $\{0,1,2\}$ given by $\mu(0) = 012$, $\mu(1) = 02$, $\mu(2) = 1$, extended by concatenation to finite words.
-/

/-- The morphism 0 -> 012, 1 -> 02, 2 -> 1 on ternary words, applied letter by letter. -/
def thue_image : List (Fin 3) → List (Fin 3) := fun u => u.flatMap fun a => match a with | 0 => [0, 1, 2] | 1 => [0, 2] | 2 => [1]
