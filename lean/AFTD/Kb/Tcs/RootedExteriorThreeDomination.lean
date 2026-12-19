import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThreeNoncut
import AFTD.Kb.Tcs.RootedExteriorCutThroughLower
import AFTD.Kb.Tcs.RootedExteriorThroughLower
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountTriangularLower
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.RootedExteriorChain
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rooted_exterior_three_domination

Topic: graphs   Node: 1ff6707fdf3f

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

For any connected rooted graph of order 3+l with l cuts away from its root, a proposed chain at parameters 3,l has both total and rooted counts no larger.
-/

open CycleCut1491 CycleCut1491.Word in
theorem rooted_exterior_three_domination (l : ℕ) (S : CycleCut1491.Word.RootedGraph)
    (hc : S.graph.Connected) (hn : Fintype.card S.V = 3+l) (hw : away S = l) :
    ∃ R : CycleCut1491.Word.RootedGraph, rooted_exterior_chain 3 l R ∧
      connected_vertex_subset_count R.graph ≤ connected_vertex_subset_count S.graph ∧
      connected_vertex_subset_count_through R.graph R.root ≤
        connected_vertex_subset_count_through S.graph S.root := by
  classical
  have he := Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_pred_self (l:ℤ)))
  by_cases hr : S.root ∈ cuts S.graph
  · let P := ThreeArm1491.arm 2 (by decide) l
    let R := close P 2 (by decide)
    refine ⟨R,Or.inr (Or.inl ⟨2,by decide,by decide,by decide,rfl⟩),?_⟩
    have hh := fold_sig (first 2 (by decide)) (List.replicate l bridge)
    rw [first_sig,bridges] at hh
    have hnP := congrArg Prod.fst hh
    have hrP := congrArg Prod.snd hh
    change (connected_vertex_subset_count P.graph : ℤ) =
      2 * x 2 + 1 - Word.delta 2 + (l:ℤ)*(x 2+2) + (l:ℤ)*(l-1)/2 at hnP
    change (connected_vertex_subset_count_through P.graph P.root : ℤ) - 1 = x 2 + l at hrP
    rw [show x 2 = 1 by decide,show Word.delta 2=0 by decide] at hnP
    rw [show x 2 = 1 by decide] at hrP
    have htotal := connected_vertex_subset_count_triangular_lower S.graph hc
    have hslope := rooted_exterior_cut_through_lower S hc (by omega) hr
    rw [hn] at htotal hslope
    obtain ⟨hnE,hrE⟩ := end_signature 2 (by decide)
    norm_num at hnE
    change (connected_vertex_subset_count_through (cut_end_gadget 2 (by decide)) ⟨0,by decide⟩ : ℤ) = 2 at hrE
    dsimp only [R,close]
    zify at htotal hslope ⊢
    rw [graph_glue_connected_induced_count,graph_glue_rooted_count_product,Nat.cast_mul]
    rw [hnE,hrE]
    constructor
    · linarith only [htotal,he,hnP,hrP]
    · linarith only [hslope,hrP]
  · let P := ThreeArm1491.arm 3 (by decide) l
    refine ⟨P,Or.inl ⟨by decide,rfl⟩,?_⟩
    unfold away at hw
    rw [Finset.erase_eq_of_notMem hr] at hw
    have htotal := connected_vertex_subset_count_three_noncut _ S hc hn (by omega)
    have hslope := (rooted_exterior_through_lower S hc (by omega)).2
      (by unfold away; rw [Finset.erase_eq_of_notMem hr]; omega)
    rw [hn] at hslope
    have hh := fold_sig (first 3 (by decide)) (List.replicate l bridge)
    rw [first_sig,bridges] at hh
    have hnP := congrArg Prod.fst hh
    have hrP := congrArg Prod.snd hh
    change (connected_vertex_subset_count P.graph : ℤ) =
      2 * x 3 + 1 - Word.delta 3 + (l:ℤ)*(x 3+2) + (l:ℤ)*(l-1)/2 at hnP
    change (connected_vertex_subset_count_through P.graph P.root : ℤ) - 1 = x 3 + l at hrP
    rw [show x 3 = 3 by decide,show Word.delta 3=1 by decide] at hnP
    rw [show x 3 = 3 by decide] at hrP
    zify at htotal hslope ⊢
    constructor
    · linarith only [htotal,he,hnP]
    · linarith only [hslope,hrP]
