import AFTD.Prelude
import AFTD.Kb.Tcs.ListIsSquarefree

/-!
# thue_good_word

Topic: combinatorics   Node: ba4d33209a4f

Provenance: helper lemma. step towards formula_fragments_len_two_avoidability_index_atleast_three

A ternary word $u$ is good if it is squarefree and contains neither of the two length-$\le 5$ factors $010$ and $02120$; this is the invariant class of words preserved by $\mu$.
-/

/-- The invariant class of ternary words: squarefree and avoiding the factors 010 and 02120. -/
def thue_good_word (u : List (Fin 3)) : Prop := list_is_squarefree u ∧ ¬ ([0, 1, 0] : List (Fin 3)).IsInfix u ∧ ¬ ([0, 2, 1, 2, 0] : List (Fin 3)).IsInfix u
