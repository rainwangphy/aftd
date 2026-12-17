import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTourDiffLattice
import AFTD.Kb.Tcs.QuarticCycleSpace
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticTourIndicator
import AFTD.Kb.Tcs.QuarticHamiltonCycles

/-!
# quartic_tour_difference_lattice_le_cycle_space

Topic: graphs   Node: c1c02a4f17e3

Provenance: formalization of a published result. Source: knowledgebase

For any finite type I with decidable equality and any simple graph G on I with decidable adjacency, if G is 4-regular (every vertex has degree 4), then the tour difference lattice quarticTourDiffLattice G is a subgroup of the integer cycle space quarticCycleSpace G.
-/

open scoped Classical in
attribute [local instance] Classical.propDecidable in
lemma quartic_tour_difference_lattice_le_cycle_space_tour_indicator_sum {I : Type} [Fintype I] [DecidableEq I]
    (G A : SimpleGraph I) [DecidableRel G.Adj]
    (hAG : A ≤ G) (hreg : A.IsRegularOfDegree 2) (u : I) :
    ∑ e ∈ Q3798Graph.star G u, quarticTourIndicator G A e = 2 := by
  have h_filter : (∑ e ∈ Q3798Graph.star G u, quarticTourIndicator G A e) =
      ((Q3798Graph.star G u).filter (fun e => e.val ∈ A.edgeSet)).card := by
    change (∑ e ∈ Q3798Graph.star G u, (if e.val ∈ A.edgeSet then (1 : ℤ) else 0)) = _
    exact Eq.symm (Finset.natCast_card_filter (fun e => e.val ∈ A.edgeSet) (Q3798Graph.star G u))
  rw [h_filter]
  have h_card : ((Q3798Graph.star G u).filter (fun e => e.val ∈ A.edgeSet)).card = (A.incidenceFinset u).card := by
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      rw [Finset.mem_filter] at he
      rw [SimpleGraph.mem_incidenceFinset]
      have hu : u ∈ (e.val : Sym2 I) := (Q3798Graph.mem_star G u e).mp he.1
      let e' : A.edgeSet := ⟨e.val, he.2⟩
      have : (e' : Sym2 I) ∈ A.incidenceSet u := by
        rw [SimpleGraph.edge_mem_incidenceSet_iff]
        exact hu
      exact this
    · intro e1 he1 e2 he2 h
      exact Subtype.ext h
    · intro b hb
      rw [SimpleGraph.mem_incidenceFinset] at hb
      have hb_edge : b ∈ A.edgeSet := SimpleGraph.incidenceSet_subset A u hb
      have hb_G : b ∈ G.edgeSet := SimpleGraph.edgeSet_mono hAG hb_edge
      have hu : u ∈ b := by
        let e' : A.edgeSet := ⟨b, hb_edge⟩
        have : (e' : Sym2 I) ∈ A.incidenceSet u := hb
        rwa [SimpleGraph.edge_mem_incidenceSet_iff] at this
      refine ⟨⟨b, hb_G⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hb_edge⟩
      rw [Q3798Graph.mem_star]
      exact hu
  rw [h_card]
  rw [SimpleGraph.card_incidenceFinset_eq_degree]
  have hdeg : A.degree u = 2 := hreg u
  rw [hdeg]
  rfl

open scoped Classical in
/-- The tour difference lattice D is contained in the integer cycle space L. -/
theorem quartic_tour_difference_lattice_le_cycle_space
    {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 4) :
    quarticTourDiffLattice G ≤ quarticCycleSpace G := by
  rw [quarticTourDiffLattice]
  rw [AddSubgroup.closure_le]
  rintro z ⟨A, hA, B, hB, rfl⟩
  intro u
  simp only [Pi.sub_apply]
  rw [Finset.sum_sub_distrib]
  have hA_sum := quartic_tour_difference_lattice_le_cycle_space_tour_indicator_sum G A hA.1 hA.2.2.1 u
  have hB_sum := quartic_tour_difference_lattice_le_cycle_space_tour_indicator_sum G B hB.1 hB.2.2.1 u
  rw [hA_sum, hB_sum, sub_self]
