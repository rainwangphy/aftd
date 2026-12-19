import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorThreeDomination
import AFTD.Kb.Tcs.RootedExteriorChainBest
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.RootedExteriorChain
import AFTD.Kb.Tcs.RootedExteriorCost
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# rooted_exterior_chain_minimum_three

Topic: graphs   Node: fe67dcb00634

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

For every natural l and real t≥0, a proposed chain at parameters 3,l minimizes the score over all connected rooted graphs of order 3+l with l cuts away from their root.
-/

open CycleCut1491.Word in
theorem rooted_exterior_chain_minimum_three (l : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ R : CycleCut1491.Word.RootedGraph, rooted_exterior_chain 3 l R ∧
      ∀ S : CycleCut1491.Word.RootedGraph, S.graph.Connected →
        Fintype.card S.V = 3+l → away S = l →
        rooted_exterior_cost t R ≤ rooted_exterior_cost t S := by
  obtain ⟨R,hr,hm⟩ := rooted_exterior_chain_best 3 l (by decide) t
  refine ⟨R,hr,?_⟩
  intro S hc hn hw
  obtain ⟨T,ht',hN,hH⟩ := rooted_exterior_three_domination l S hc hn hw
  refine le_trans (hm T ht') ?_
  exact add_le_add (Nat.cast_le.mpr hN) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) ht)
