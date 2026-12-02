import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineTreeCode
import AFTD.Kb.Tcs.GuillotineTreeRectangles
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.NatSelfDelimitingCode

/-!
# guillotine_tree_rectangles_length_le_code_length

Topic: algorithms   Node: 92fc7e27a1fc

Provenance: helper lemma. Sanity lemma for guillotine_tree_code, the tree code in the main statement of OP-2564 (arXiv:2611.36704 (Complete Rectangulations are no Easier to Guard)): the input word is at least as long as the number n of rectangles, so the encoding is not padded below n and time polynomial in the word length is the right notion.

For every box b and tree t over ℕ, the number of rectangles (guillotine_tree_rectangles b t).length is at most the length of guillotine_tree_code t.
-/

theorem guillotine_tree_rectangles_length_le_code_length (b : BoundingBox ℕ) (t : GuillotineTree ℕ) :
    (guillotine_tree_rectangles b t).length ≤ (guillotine_tree_code t).length := by
  induction t generalizing b with
  | leaf => simp [guillotine_tree_rectangles, guillotine_tree_code]
  | cutH y a c iha ihc =>
    have := iha { b with ymax := y }; have := ihc { b with ymin := y }
    simp [guillotine_tree_rectangles, guillotine_tree_code]; omega
  | cutV y a c iha ihc =>
    have := iha { b with xmax := y }; have := ihc { b with xmin := y }
    simp [guillotine_tree_rectangles, guillotine_tree_code]; omega
