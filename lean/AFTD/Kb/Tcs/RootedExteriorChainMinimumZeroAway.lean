import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorZeroDomination
import AFTD.Kb.Tcs.RootedExteriorChainBest
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.RootedExteriorChain
import AFTD.Kb.Tcs.RootedExteriorCost
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# rooted_exterior_chain_minimum_zero_away

Topic: graphs   Node: c0e7703cf8e4

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

For all a≥2 and real weights t≥0 a proposed chain with parameters a,0 minimizes N+t h over all connected rooted graphs of order a with no cuts away from the root.
-/

open CycleCut1491.Word in
theorem rooted_exterior_chain_minimum_zero_away (a : ℕ) (ha : 2 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    ∃ R : CycleCut1491.Word.RootedGraph, rooted_exterior_chain a 0 R ∧
      ∀ S : CycleCut1491.Word.RootedGraph, S.graph.Connected →
        Fintype.card S.V = a+0 → away S = 0 →
        rooted_exterior_cost t R ≤ rooted_exterior_cost t S := by
  obtain ⟨R,hr,hm⟩ := rooted_exterior_chain_best a 0 ha t
  refine ⟨R,hr,?_⟩
  intro S hc hn hw
  obtain ⟨T,ht',hN,hH⟩ := rooted_exterior_zero_domination a ha S hc hn hw
  refine le_trans (hm T ht') ?_
  exact add_le_add (Nat.cast_le.mpr hN) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) ht)
