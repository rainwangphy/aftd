import AFTD.Prelude
import AFTD.Kb.Tcs.IsWitnessSystem
import AFTD.Kb.Tcs.WitnessAuxiliaryGraph
import AFTD.Kb.Tcs.GraphDegenerate
import AFTD.Kb.Tcs.WitnessAuxiliaryGraphDegeneracyOfStrong2Reach
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# witness_auxiliary_graph_degeneracy_of_scol_2

Topic: graphs   Node: bcf95beeb9d5

Provenance: formalization of a published result. Source: arXiv:2612.46373 Lemma 4.1

Let r ≥ 1 and s ≥ 1 be integers, and let G be a finite simple graph. If the strong 2-coloring number scol₂(G) ≤ s (that is, there exists a linear ordering L of V(G) such that |SReach₂[G, L, x]| ≤ s for all x), then every witness auxiliary graph Q_W of G with parameter r is (s - 1)r-degenerate.
-/

open Classical in
/-- Every witness auxiliary graph with parameter r is (s - 1)r-degenerate when scol₂(G) ≤ s. -/
theorem witness_auxiliary_graph_degeneracy_of_scol_2
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hscol : ∃ (L : LinearOrder V), ∀ x : V,
      (Finset.univ.filter (fun y => @LE.le V L.toLE y x ∧
        (y = x ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y ∧ @LT.lt V L.toLT x z))).card ≤ s)
    (W : V → Finset V) (hW : is_witness_system G r W) :
    graph_degenerate (witness_auxiliary_graph G W) ((s - 1) * r) := by
  rcases hscol with ⟨L, hreach⟩
  let _ : LinearOrder V := L
  have hprec : ∀ x : V, (Finset.univ.filter (fun y => G.Adj x y ∧ y < x)).card ≤ s - 1 := by
    intro x
    have hxS : x ∈ Finset.univ.filter (fun y => y ≤ x ∧ (y = x ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y ∧ x < z)) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ x, le_rfl, Or.inl rfl⟩
    have hS_card : ((Finset.univ.filter (fun y => y ≤ x ∧ (y = x ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y ∧ x < z))).erase x).card ≤ s - 1 := by
      rw [Finset.card_erase_of_mem hxS]
      exact Nat.sub_le_sub_right (hreach x) 1
    have hsub : Finset.univ.filter (fun y => G.Adj x y ∧ y < x) ⊆
        (Finset.univ.filter (fun y => y ≤ x ∧ (y = x ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y ∧ x < z))).erase x := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rcases hy with ⟨-, hadj, hyx⟩
      rw [Finset.mem_erase]
      refine ⟨ne_of_lt hyx, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ y, le_of_lt hyx, Or.inr (Or.inl hadj)⟩
    exact (Finset.card_le_card hsub).trans hS_card
  have h := witness_auxiliary_graph_degeneracy_of_strong_2_reach G r (s - 1) s hr hs hprec hreach W hW
  have harith : (s - 1) * (r - 1) + s - 1 = (s - 1) * r := by
    have : (s - 1) * (r - 1) + s - 1 = (s - 1) * (r - 1) + (s - 1) := by omega
    rw [this]
    have hr' : (r - 1) + 1 = r := Nat.sub_add_cancel hr
    calc
      (s - 1) * (r - 1) + (s - 1) = (s - 1) * (r - 1) + (s - 1) * 1 := by rw [mul_one]
      _ = (s - 1) * ((r - 1) + 1) := by rw [← mul_add]
      _ = (s - 1) * r := by rw [hr']
  rw [harith] at h
  exact h
