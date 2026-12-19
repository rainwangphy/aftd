import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorCutSplit
import AFTD.Kb.Tcs.RootedExteriorThroughLower
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rooted_exterior_cut_through_lower

Topic: graphs   Node: 4b8fdbf897b4

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

In a connected graph of order n≥2 rooted at a cut vertex at least 2n−2 connected induced sets contain the root.
-/

open CycleCut1491 CycleCut1491.Word in
theorem rooted_exterior_cut_through_lower (S : CycleCut1491.Word.RootedGraph)
    (hg : S.graph.Connected) (hs : 2 ≤ Fintype.card S.V) (hr : S.root ∈ cuts S.graph) :
    2 * Fintype.card S.V ≤ connected_vertex_subset_count_through S.graph S.root + 2 := by
  obtain ⟨A,B,ca,cb,na,nb,en,_,_,eH⟩ := rooted_exterior_cut_split S hg hs hr
  have h := Nat.mul_le_mul (rooted_exterior_through_lower A ca na).1
    (rooted_exterior_through_lower B cb nb).1
  rw [eH]
  have he : 2 * Fintype.card S.V ≤ Fintype.card A.V * Fintype.card B.V + 2 := by
    zify at na nb en ⊢
    linarith only [en,mul_nonneg (sub_nonneg.mpr na) (sub_nonneg.mpr nb)]
  omega
