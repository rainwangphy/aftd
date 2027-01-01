import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphRamseyNumberEqOfPropOfNotPropPred
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty
import AFTD.Kb.Tcs.BookGraph

/-!
# op_4828_book_ramsey_75_76_of_upper_and_lower

Topic: combinatorics   Node: f01ff32d7cf3

Provenance: helper lemma. arXiv:2612.48612 Sec. 7 -- Exact book Ramsey numbers from two-block constructions and the consecutive cases through n=75

If every 2-coloring of the edges of K_303 contains a red B_75 or a blue B_76, and there exists a 2-coloring of K_302 containing neither, then the book Ramsey number R(B_75, B_76) equals 303.
-/

/-- If the two-color Ramsey property for (B_75, B_76) holds at 303 and fails at 302, then R(B_75, B_76) = 303. -/
theorem op_4828_book_ramsey_75_76_of_upper_and_lower
    (hupper : simple_graph_ramsey_property (book_graph 75) (book_graph 76) 303)
    (hlower : ¬ simple_graph_ramsey_property (book_graph 75) (book_graph 76) 302) :
    simple_graph_ramsey_number (book_graph 75) (book_graph 76) = 303 := simple_graph_ramsey_number_eq_of_prop_of_not_prop_pred (book_graph 75) (book_graph 76) 303 (by decide) hupper hlower
