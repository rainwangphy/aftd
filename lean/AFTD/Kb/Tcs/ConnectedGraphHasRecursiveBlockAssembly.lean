import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexSeparatesIntoTwoSmallerRootedGraphs
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# connected_graph_has_recursive_block_assembly

Topic: graphs   Node: 8a77a5ded25d

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Every nontrivial finite connected rooted graph admits a recursive graph-level decomposition into one-vertex gluings of connected pieces remaining connected after any vertex deletion. Both recursive children always have fewer vertices.
-/

section
namespace CutSeparator1491
open CycleCut1491 CycleCut1491.Word
inductive Assembly : RootedGraph → Prop
  | atom (T : RootedGraph) (validT : valid T)
      (indecomposable : ∀ x : T.V, (T.graph.induce ({x}ᶜ : Set T.V)).Connected) : Assembly T
  | join (T H K : RootedGraph) (left : Assembly H) (right : Assembly K)
      (smallH : Fintype.card H.V < Fintype.card T.V) (smallK : Fintype.card K.V < Fintype.card T.V)
      (e : Nonempty (T.graph ≃g graph_glue_at_root H.graph K.graph H.root K.root)) : Assembly T

theorem all_assemble (T : RootedGraph) (hT : valid T) : Assembly T := by
  classical
  by_cases base : ∀ x : T.V, (T.graph.induce ({x}ᶜ : Set T.V)).Connected
  · exact .atom T hT base
  · push_neg at base
    obtain ⟨r,hr⟩ := base
    have other : ∃ x : T.V, x≠r := by
      obtain ⟨x,hx⟩ := hT.2
      by_cases h : r=T.root
      · exact ⟨x,h ▸ hx⟩
      · exact ⟨T.root,Ne.symm h⟩
    obtain ⟨H,K,hH,hK,hh,hk,e⟩ := split T.graph r hT.1 other hr
    exact .join T H K (all_assemble H hH) (all_assemble K hK) hh hk e
termination_by Fintype.card T.V

end CutSeparator1491
end

theorem connected_graph_has_recursive_block_assembly (T : CycleCut1491.Word.RootedGraph) (hT : CycleCut1491.Word.valid T) : CutSeparator1491.Assembly T := by exact CutSeparator1491.all_assemble T hT
