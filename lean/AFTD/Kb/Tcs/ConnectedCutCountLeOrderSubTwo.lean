import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorCutSplit
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# connected_cut_count_le_order_sub_two

Topic: graphs   Node: 68c9b847829f

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

In a connected rooted graph of order n≥2, the number of cut vertices is at most n−2.
-/

open CycleCut1491 CycleCut1491.Word in
theorem connected_cut_count_le_order_sub_two (n : ℕ) (S : CycleCut1491.Word.RootedGraph)
    (hg : S.graph.Connected) (hs : Fintype.card S.V = n) (hn : 2 ≤ n) :
    (cuts S.graph).card + 2 ≤ n := by
  classical
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : (cuts S.graph).Nonempty
    · obtain ⟨v,hv⟩ := h
      let T : RootedGraph := { S with root := v }
      obtain ⟨A,B,ca,cb,na,nb,en,ew,_⟩ :=
        rooted_exterior_cut_split T hg (show 2 ≤ Fintype.card S.V by omega) hv
      change Fintype.card S.V + 1 = _ at en
      change ((cuts S.graph).erase v).card = ((cuts A.graph).erase A.root).card +
        ((cuts B.graph).erase B.root).card at ew
      rw [Finset.card_erase_of_mem hv] at ew
      have a := ih (Fintype.card A.V) (by omega) A ca rfl na
      have b := ih (Fintype.card B.V) (by omega) B cb rfl nb
      have aa := Finset.card_le_card (Finset.erase_subset A.root (cuts A.graph))
      have bb := Finset.card_le_card (Finset.erase_subset B.root (cuts B.graph))
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
    omega
