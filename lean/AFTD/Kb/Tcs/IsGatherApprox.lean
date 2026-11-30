import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeWeightedGraph
import AFTD.Kb.Tcs.IsRGather
import AFTD.Kb.Tcs.GatherDiam

/-!
# is_gather_approx

Topic: approximation   Node: 15131f11feef

Provenance: formalization of a published result. Source: arXiv:2611.30875 Theorem 4.3

A collection of subsets S : Set (Set V) is a beta-approximation to unrestricted r-gather in an edge-weighted graph G on vertex type V if is_r_gather r S holds and for every r-gather S_star of V (is_r_gather r S_star), gather_diam G S ≤ beta * gather_diam G S_star.
-/

/-- A partition S is a β-approximation to unrestricted r-gather in G if its diameter is at most β times that of any valid r-gather. -/
def is_gather_approx {V : Type*} (G : EdgeWeightedGraph V) (r : ℕ) (β : ℝ) (S : Set (Set V)) : Prop := is_r_gather r S ∧ ∀ S_star, is_r_gather r S_star → gather_diam G S ≤ β * gather_diam G S_star
