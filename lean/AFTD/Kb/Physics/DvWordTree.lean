import AFTD.Prelude
import AFTD.Kb.Physics.DvLetterTree
import AFTD.Kb.Physics.DvSpSubst
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# dv_word_tree

Topic: quantum_mechanics   Node: 55b42701ec38

Provenance: helper lemma. step towards dv_periodic_diamond_balanced_minimizer_le_32

The series-parallel tree of a binary word: fold the substitution of the letter tree dv_letter_tree k b along the word, starting from the leaf tree. Under dv_sp_concurrence_eval it evaluates exactly the iterated word map dv_word_map k w.
-/

/-- Series-parallel tree representing the word map dv_word_map k w. -/
def dv_word_tree (k : ℕ) (w : List Bool) : SeriesParallelTree := w.foldl (fun T b => dv_sp_subst (dv_letter_tree k b) T) SeriesParallelTree.leaf
