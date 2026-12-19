import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorChain
import AFTD.Kb.Tcs.RootedExteriorCost
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets
import AFTD.Kb.Tcs.RootedConnectedSetCountGeTerminalPrefix
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# rooted_exterior_chain_prefix_persists

Topic: graphs   Node: fc652a830875

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

For a ≥ 2, l natural and real weights q ≤ t, suppose the arm formed by E_a with l bridges and rooted at the far tip minimizes the score at q among connected rooted graphs of order a+l with l cuts away from the root. Then a member of the proposed families attains the minimum over the same domain at weight t.
-/

open CycleCut1491.Word in
theorem rooted_exterior_chain_prefix_persists (a l : ℕ) (ha : 2 ≤ a)
    (q t : ℝ) (hqt : q ≤ t)
    (opt : ∀ S : CycleCut1491.Word.RootedGraph, S.graph.Connected →
      Fintype.card S.V = a+l → CycleCut1491.Word.away S = l →
      rooted_exterior_cost q (ThreeArm1491.arm a ha l) ≤ rooted_exterior_cost q S) :
    ∃ R : CycleCut1491.Word.RootedGraph, rooted_exterior_chain a l R ∧
      ∀ S : CycleCut1491.Word.RootedGraph, S.graph.Connected →
        Fintype.card S.V = a+l → CycleCut1491.Word.away S = l →
        rooted_exterior_cost t R ≤ rooted_exterior_cost t S := by
  refine ⟨ThreeArm1491.arm a ha l,Or.inl ⟨ha,rfl⟩,?_⟩
  intro S hc hn hw
  have hh := rooted_connected_set_count_ge_terminal_prefix S.graph S.root hc
    (by change 2 ≤ Fintype.card S.V - away S; omega)
  have hi : connected_vertex_subset_count_through (ThreeArm1491.arm a ha l).graph
      (ThreeArm1491.arm a ha l).root ≤ connected_vertex_subset_count_through S.graph S.root := by
    dsimp only at hh
    have he : ((CycleCut1491.cuts S.graph).erase S.root).card = l := hw
    have same (b t : ℕ) (hb : 2 ≤ b) (eb : b = a) (et : t = l) :
        CutRootTransfer1491.terminalPrefix b hb t = ThreeArm1491.arm a ha l := by
      subst b t
      rfl
    rw [same _ _ _ (by rw [he,hn,Nat.add_sub_cancel]) he] at hh
    exact hh
  have base := opt S hc hn hw
  unfold rooted_exterior_cost at base ⊢
  have hR := Nat.cast_le (α:=ℝ) |>.mpr hi
  linarith only [base,mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hqt)]
