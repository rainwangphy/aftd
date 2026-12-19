import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorZeroBound
import AFTD.Kb.Tcs.RootedExteriorZeroGlueBound
import AFTD.Kb.Tcs.RootedExteriorCutSplit
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets
import AFTD.Kb.Tcs.RootedConnectedSetCountGeTerminalPrefix
import AFTD.Kb.Tcs.CutMaximumTerminalPrefixDominatesInwardFiberOfEveryBranchingBlock
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountTriangularLower
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough

/-!
# rooted_exterior_zero_profile

Topic: graphs   Node: 639c8e77f053

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

Every connected rooted graph of order n at least two with no cut vertices other than possibly its root satisfies the zero-away bound on its pair of total and rooted counts.
-/

open CycleCut1491 CycleCut1491.Word in
theorem rooted_exterior_zero_profile (n : ℕ) (hn : 2 ≤ n) (T : CycleCut1491.Word.RootedGraph)
    (hg : T.graph.Connected) (hcard : Fintype.card T.V = n) (hw : away T = 0) :
    rooted_exterior_zero_bound n (connected_vertex_subset_count T.graph)
      (connected_vertex_subset_count_through T.graph T.root) := by
  classical
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    have hh : x n + 1 ≤ (connected_vertex_subset_count_through T.graph T.root : ℤ) := by
      have hx : ((cuts T.graph).erase T.root).card = 0 := hw
      have h := rooted_connected_set_count_ge_terminal_prefix T.graph T.root hg (by omega)
      dsimp only at h
      rw [CutRootTransfer1491.prefix_count,hx,hcard,Nat.sub_zero,Nat.choose_two_right] at h
      unfold x
      omega
    by_cases ht : T.root ∈ cuts T.graph
    · obtain ⟨A,B,ca,cb,na,nb,en,ew,eN,eH⟩ := rooted_exterior_cut_split T hg (by omega) ht
      have hA := ih (Fintype.card A.V) (by omega) na A ca rfl (by omega)
      have hB := ih (Fintype.card B.V) (by omega) nb B cb rfl (by omega)
      rw [eH,Nat.cast_mul] at hh
      rw [eN,eH,Nat.cast_mul]
      exact rooted_exterior_zero_glue_bound _ _ _ _ _ _ _ na nb (by omega) hA hB hh
    refine ⟨hh,Or.inl ?_⟩
    have hd (v : T.V) : (T.graph.induce ({v}ᶜ : Set T.V)).Connected := by
      by_contra h
      have hm := (mem_cuts T.graph v).mpr h
      have he : (cuts T.graph).erase T.root = ∅ := Finset.card_eq_zero.mp hw
      rw [Finset.erase_eq_of_notMem ht] at he
      simp [he] at hm
    have low : n*(n-1)+1 ≤ connected_vertex_subset_count T.graph := by
      by_cases h : 3 ≤ n
      · simpa only [hcard] using ThreeArm1491.total_low T.graph (by omega) hg hd
      have he := connected_vertex_subset_count_triangular_lower T.graph hg
      rw [hcard,show n=2 by omega] at he
      rw [show n=2 by omega]
      omega
    unfold x CycleCut1491.Word.delta
    split <;> omega
