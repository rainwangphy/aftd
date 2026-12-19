import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedCutCountLeOrderSubTwo
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.RootedConnectedSetCountGeTerminalPrefix
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough

/-!
# rooted_exterior_through_lower

Topic: graphs   Node: 0d4508b79fe9

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

In a connected rooted graph of order n≥2, there are at least n connected induced sets through the root and at least n+1 if n exceeds the number of cuts away from the root by at least three.
-/

open CycleCut1491 CycleCut1491.Word in
theorem rooted_exterior_through_lower (S : CycleCut1491.Word.RootedGraph)
    (hg : S.graph.Connected) (hs : 2 ≤ Fintype.card S.V) :
    Fintype.card S.V ≤ connected_vertex_subset_count_through S.graph S.root ∧
    (away S + 3 ≤ Fintype.card S.V →
      Fintype.card S.V + 1 ≤ connected_vertex_subset_count_through S.graph S.root) := by
  have sz := connected_cut_count_le_order_sub_two _ S hg rfl hs
  have u : away S ≤ (cuts S.graph).card :=
    Finset.card_le_card (Finset.erase_subset S.root (cuts S.graph))
  have h := rooted_connected_set_count_ge_terminal_prefix S.graph S.root hg
    (by change 2 ≤ Fintype.card S.V - away S; omega)
  dsimp only at h
  rw [CutRootTransfer1491.prefix_count,Nat.choose_two_right] at h
  let b := Fintype.card S.V - away S
  change 1+b*(b-1)/2+away S ≤ _ at h
  have hb : 2 ≤ b := by unfold b; omega
  have he : b+away S = Fintype.card S.V := by unfold b; omega
  have h1 := Nat.mul_le_mul_right (b-1) hb
  constructor
  · omega
  intro h3
  have h2 := Nat.mul_le_mul_left b (show 2 ≤ b-1 by omega)
  omega
