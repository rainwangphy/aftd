import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceFlipAdjacent
import AFTD.Kb.GameTheoryEconomics.NecklaceFairBisection
import AFTD.Kb.GameTheoryEconomics.TwoColorNecklaceCutCount

/-!
# necklace_flip_graph_walk

Topic: fair_division   Node: 9ada85ec6680

Provenance: formalization of a published result. Source: arXiv:2612.09956 (Fair splitting of necklaces with valued beads), Section 4.7: the flip graph G_r(N) has as vertices the fair bisections of N with at most r cuts, two of them adjacent if they differ by a flip of two beads of the same colour; this is the existence of a walk in it between two given bisections.

Walks in the flip graph G_r(N) of a coloured open necklace. With n k : ℕ implicit, it takes, in this order, a colouring c : Fin n → Fin k, a number r : ℕ and two bisections B, B' : Fin n → Bool, and returns a Prop, the conjunction of two parts: first, (necklace_fair_bisection c B ∧ two_color_necklace_cut_count B ≤ r), i.e. B is a fair bisection of c with at most r cuts; second, B' is related to B by the reflexive transitive closure (Relation.ReflTransGen, started at B) of the step relation on bisections X Y : Fin n → Bool given by necklace_flip_adjacent c X Y ∧ necklace_fair_bisection c Y ∧ two_color_necklace_cut_count Y ≤ r (Y is obtained from X by a flip and Y is a fair bisection with at most r cuts). So every bisection on the walk, including B and B', is a vertex of G_r(N).
-/

def necklace_flip_graph_walk {n k : ℕ} (c : Fin n → Fin k) (r : ℕ) (B B' : Fin n → Bool) : Prop := (necklace_fair_bisection c B ∧ two_color_necklace_cut_count B ≤ r) ∧ Relation.ReflTransGen (fun X Y : Fin n → Bool => necklace_flip_adjacent c X Y ∧ necklace_fair_bisection c Y ∧ two_color_necklace_cut_count Y ≤ r) B B'
