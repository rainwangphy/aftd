import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorCutSplit
import AFTD.Kb.Tcs.RootedExteriorThroughLower
import AFTD.Kb.Tcs.RootedExteriorCutThroughLower
import AFTD.Kb.Tcs.RootedExteriorGapGlue
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountTriangularLower
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# connected_vertex_subset_count_three_noncut

Topic: graphs   Node: d2c5eda21b45

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

For a connected graph of order n with at least three vertices that are not cuts, the number of nonempty connected induced sets is at least n(n+1)/2 + n−3.
-/

open CycleCut1491 CycleCut1491.Word in
theorem connected_vertex_subset_count_three_noncut (n : ℕ) (S : CycleCut1491.Word.RootedGraph)
    (hg : S.graph.Connected) (hs : Fintype.card S.V = n) (hn : (cuts S.graph).card + 3 ≤ n) :
    n*(n+1)+2*n ≤ 2*connected_vertex_subset_count S.graph+6 := by
  classical
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : (cuts S.graph).Nonempty
    · have hp := Finset.card_pos.mpr h
      obtain ⟨v,hv⟩ := h
      let T : RootedGraph := { S with root := v }
      obtain ⟨A,B,ca,cb,na,nb,en,ew,eN,_⟩ :=
        rooted_exterior_cut_split T hg (show 2 ≤ Fintype.card S.V by omega) hv
      change Fintype.card S.V + 1 = _ at en
      change ((cuts S.graph).erase v).card = away A + away B at ew
      rw [Finset.card_erase_of_mem hv] at ew
      have big (R : RootedGraph) (hc : R.graph.Connected) (he : Fintype.card R.V < n)
          (hw : away R + 3 ≤ Fintype.card R.V) :
          Fintype.card R.V + 1 ≤ connected_vertex_subset_count_through R.graph R.root ∧
          Fintype.card R.V * (Fintype.card R.V+1) + 4*Fintype.card R.V ≤
            2*connected_vertex_subset_count R.graph +
            2*connected_vertex_subset_count_through R.graph R.root + 4 := by
        have hi := (rooted_exterior_through_lower R hc (by omega)).2 hw
        refine ⟨hi,?_⟩
        by_cases hc' : R.root ∈ cuts R.graph
        · have r := rooted_exterior_cut_through_lower R hc (by omega) hc'
          have m := connected_vertex_subset_count_triangular_lower R.graph hc
          omega
        unfold away at hw
        rw [Finset.erase_eq_of_notMem hc'] at hw
        have m := ih _ he R hc rfl hw
        omega
      have choice : away A + 3 ≤ Fintype.card A.V ∨ away B + 3 ≤ Fintype.card B.V := by omega
      have ht := connected_vertex_subset_count_triangular_lower A.graph ca
      have hu := connected_vertex_subset_count_triangular_lower B.graph cb
      have hk := (rooted_exterior_through_lower A ca na).1
      have hj := (rooted_exterior_through_lower B cb nb).1
      have en' : n + 1 = Fintype.card A.V + Fintype.card B.V := by omega
      change n*(n+1)+2*n ≤ 2*connected_vertex_subset_count T.graph+6
      zify at na nb en' ht hu hk hj ⊢
      rw [eN]
      apply rooted_exterior_gap_glue _ _ _ _ _ _ _ na nb en' ht hk hu hj
      rcases choice with h|h
      · left; exact_mod_cast big A ca (by omega) h
      · right; exact_mod_cast big B cb (by omega) h
    have hd (v : S.V) : (S.graph.induce ({v}ᶜ : Set S.V)).Connected :=
      by_contra fun hh => h ⟨v,(mem_cuts _ _).mpr hh⟩
    have low := ThreeArm1491.total_low S.graph (by omega) hg hd
    rw [hs] at low
    zify [show 1 ≤ n by omega] at low ⊢
    linarith only [low,sq_nonneg ((n:ℤ)-3),show (3:ℤ) ≤ n by omega]
