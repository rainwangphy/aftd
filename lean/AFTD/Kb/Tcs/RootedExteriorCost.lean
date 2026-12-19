import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough

/-!
# rooted_exterior_cost

Topic: graphs   Node: 02d79c4fc7a4

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

For a real weight q and a finite rooted simple graph R, the score N(R)+q h(R) counts all nonempty connected induced vertex sets with unit weight, adding q for each such set that contains the root.
-/

noncomputable def rooted_exterior_cost (q : ℝ) (R : CycleCut1491.Word.RootedGraph) : ℝ :=
  (connected_vertex_subset_count R.graph : ℝ) +
    q * (connected_vertex_subset_count_through R.graph R.root : ℝ)
