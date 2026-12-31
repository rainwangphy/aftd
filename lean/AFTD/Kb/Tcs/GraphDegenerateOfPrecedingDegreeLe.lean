import AFTD.Prelude
import AFTD.Kb.Tcs.GraphDegenerate
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# graph_degenerate_of_preceding_degree_le

Topic: graphs   Node: 702ebc533c58

Provenance: helper lemma. arXiv:2612.46373 Lemma 4.1 proof

Let G be a finite simple graph and let L be a linear ordering of V(G). If every vertex x has at most d preceding neighbors (neighbors y with y < x in L), then G is d-degenerate.
-/

open Classical in
/-- A finite simple graph admitting a linear ordering where every vertex has backward degree at most d is d-degenerate. -/
theorem graph_degenerate_of_preceding_degree_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [LinearOrder V] (d : ℕ)
    (h : ∀ x : V, (Finset.univ.filter (fun y => G.Adj x y ∧ y < x)).card ≤ d) :
    graph_degenerate G d := by
  intro S hS
  let x := S.max' hS
  have hx : x ∈ S := Finset.max'_mem S hS
  refine ⟨x, hx, ?_⟩
  have hsub : S.filter (fun u => G.Adj x u) ⊆ Finset.univ.filter (fun y => G.Adj x y ∧ y < x) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨hu.2, ?_⟩
    have hle : u ≤ x := Finset.le_max' S u hu.1
    have hne : u ≠ x := by
      rintro rfl
      exact G.irrefl hu.2
    exact lt_of_le_of_ne hle hne
  exact le_trans (Finset.card_le_card hsub) (h x)
