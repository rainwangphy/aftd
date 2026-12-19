import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorChain
import AFTD.Kb.Tcs.RootedExteriorCost
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountTriangularLower
import AFTD.Kb.Tcs.RootedExteriorChainPrefixPersists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough

/-!
# rooted_exterior_chain_minimum_two

Topic: graphs   Node: c587d0f8554b

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

For every natural l and real q ≥ 0, some R with rooted_exterior_chain 2 l R has rooted_exterior_cost q R at most that of every connected rooted graph of order 2+l with l cut vertices other than its root.
-/

open CycleCut1491.Word in
theorem rooted_exterior_chain_minimum_two (l : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ∃ R : CycleCut1491.Word.RootedGraph, rooted_exterior_chain 2 l R ∧
      ∀ S : CycleCut1491.Word.RootedGraph, S.graph.Connected →
        Fintype.card S.V = 2+l → CycleCut1491.Word.away S = l →
        rooted_exterior_cost q R ≤ rooted_exterior_cost q S := by
  apply rooted_exterior_chain_prefix_persists 2 l (by decide) 0 q hq
  intro S hc hn _
  let R := ThreeArm1491.arm 2 (by decide) l
  have count : 2 * connected_vertex_subset_count R.graph = (2+l)*(2+l+1) := by
    have h := fold_sig (first 2 (by decide)) (List.replicate l bridge)
    rw [first_sig,bridges] at h
    have e := congrArg Prod.fst h
    change (connected_vertex_subset_count R.graph : ℤ) =
      2 * x 2 + 1 - delta 2 + (l:ℤ)*(x 2+2) + (l:ℤ)*(l-1)/2 at e
    rw [show x 2 = 1 by decide,show delta 2=0 by decide] at e
    have he := Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_pred_self (l:ℤ)))
    zify
    linarith only [e,he]
  have low := connected_vertex_subset_count_triangular_lower S.graph hc
  rw [hn] at low
  have hle : connected_vertex_subset_count R.graph ≤ connected_vertex_subset_count S.graph := by omega
  simpa [rooted_exterior_cost,R] using hle
