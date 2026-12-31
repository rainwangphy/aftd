import AFTD.Prelude
import AFTD.Kb.Tcs.IsWitnessSystem
import AFTD.Kb.Tcs.WitnessAuxiliaryGraph
import AFTD.Kb.Tcs.GraphDegenerate
import AFTD.Kb.Tcs.WitnessAuxiliaryGraphPrecedingNeighborsSubset
import AFTD.Kb.Tcs.GraphDegenerateOfPrecedingDegreeLe
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# witness_auxiliary_graph_degeneracy_of_strong_2_reach

Topic: graphs   Node: a16319715fba

Provenance: formalization of a published result. Source: arXiv:2612.46373 Lemma 4.1

Let r ≥ 1, s₁ ≥ 0, and s ≥ 1 be integers, let G be a finite simple graph, and let L be a linear ordering of V(G) in which every vertex has at most s₁ preceding neighbors and |SReach₂[G, L, x]| ≤ s for every vertex x. Then every witness auxiliary graph Q_W of G with parameter r is (s₁(r - 1) + s - 1)-degenerate.
-/

open Classical in
/-- Every witness auxiliary graph with parameter r is (s₁(r - 1) + s - 1)-degenerate under strong 2-reachability ordering. -/
theorem witness_auxiliary_graph_degeneracy_of_strong_2_reach
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LinearOrder V] (r s₁ s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hprec : ∀ x : V, (Finset.univ.filter (fun y => G.Adj x y ∧ y < x)).card ≤ s₁)
    (hreach : ∀ x : V, (Finset.univ.filter (fun y => y ≤ x ∧ (y = x ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y ∧ x < z))).card ≤ s)
    (W : V → Finset V) (hW : is_witness_system G r W) :
    graph_degenerate (witness_auxiliary_graph G W) (s₁ * (r - 1) + s - 1) := by
  apply graph_degenerate_of_preceding_degree_le
  intro x
  set S := Finset.univ.filter (fun y => y ≤ x ∧ (y = x ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y ∧ x < z))
  set Z := Finset.univ.filter (fun z => G.Adj x z ∧ z < x ∧ x ∈ W z)
  set U := Z.biUnion (fun z => (W z).erase x)
  have hxS : x ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ x, le_rfl, Or.inl rfl⟩
  have hS_card : (S.erase x).card ≤ s - 1 := by
    rw [Finset.card_erase_of_mem hxS]
    exact Nat.sub_le_sub_right (hreach x) 1
  have hZ_le : Z.card ≤ s₁ := by
    have : Z ⊆ Finset.univ.filter (fun z => G.Adj x z ∧ z < x) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
    exact (Finset.card_le_card this).trans (hprec x)
  have hW_le : ∀ z ∈ Z, ((W z).erase x).card ≤ r - 1 := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hxW : x ∈ W z := hz.2.2.2
    rw [Finset.card_erase_of_mem hxW]
    have hWz_card : (W z).card = min (G.degree z) r := hW.2 z
    have : (W z).card ≤ r := by
      rw [hWz_card]
      exact min_le_right _ _
    exact Nat.sub_le_sub_right this 1
  have hU_card : U.card ≤ s₁ * (r - 1) := by
    have h1 : U.card ≤ ∑ z ∈ Z, ((W z).erase x).card := Finset.card_biUnion_le
    have h2 : ∑ z ∈ Z, ((W z).erase x).card ≤ ∑ z ∈ Z, (r - 1) := Finset.sum_le_sum hW_le
    have h3 : ∑ z ∈ Z, (r - 1) = Z.card * (r - 1) := by simp
    have h4 : Z.card * (r - 1) ≤ s₁ * (r - 1) := Nat.mul_le_mul_right (r - 1) hZ_le
    exact h1.trans (h2.trans (h3.trans_le h4))
  have hsub : Finset.univ.filter (fun y => (witness_auxiliary_graph G W).Adj x y ∧ y < x) ⊆ S.erase x ∪ U := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rcases hy with ⟨-, hadj, hyx⟩
    have hne : y ≠ x := ne_of_lt hyx
    have hle : y ≤ x := le_of_lt hyx
    rw [Finset.mem_union]
    have hadj' := hadj.2
    rcases hadj' with hG | ⟨v, hxv, hyv⟩
    · left
      rw [Finset.mem_erase]
      refine ⟨hne, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hle, Or.inr (Or.inl hG)⟩
    · have hx_adj : G.Adj x v := by
        have := hW.1 v hxv
        rw [SimpleGraph.mem_neighborFinset] at this
        exact this.symm
      have hy_adj : G.Adj v y := by
        have := hW.1 v hyv
        rw [SimpleGraph.mem_neighborFinset] at this
        exact this
      have hne_vx : v ≠ x := by
        rintro rfl
        exact G.irrefl hx_adj
      rcases lt_or_gt_of_ne hne_vx with hvx | hxv_lt
      · right
        rw [Finset.mem_biUnion]
        refine ⟨v, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hx_adj, hvx, hxv⟩
        · rw [Finset.mem_erase]
          exact ⟨hne, hyv⟩
      · left
        rw [Finset.mem_erase]
        refine ⟨hne, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hle, Or.inr (Or.inr ⟨v, hx_adj, hy_adj, hxv_lt⟩)⟩
  have h_le := (Finset.card_le_card hsub).trans (Finset.card_union_le (S.erase x) U)
  have h_bound : (S.erase x).card + U.card ≤ s₁ * (r - 1) + s - 1 := by
    omega
  exact h_le.trans h_bound
