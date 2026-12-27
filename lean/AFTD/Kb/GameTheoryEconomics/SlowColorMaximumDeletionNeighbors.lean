import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorVertexMarginal

/-!
# slow_color_maximum_deletion_neighbors

Topic: combinatorial_games   Node: e263052d9307

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

If deleting a vertex of degree d saves the maximum possible d+1 slow-color points, every neighbor has degree at least d in that induced graph.
-/

open Finset in
theorem slow_color_maximum_deletion_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (W : Finset V) (hx : x ∉ W)
    (d : ℕ) (hd : d = (W.filter (G.Adj x)).card)
    (gain : sumColorCost.aux G W.card W le_rfl + 1 + d ≤
      sumColorCost.aux G (insert x W).card (insert x W) le_rfl)
    (y : V) (hy : y ∈ W) (adj : G.Adj x y) :
    d ≤ 1 + (W.filter (G.Adj y)).card := by
  classical
  let D := W.filter (G.Adj x)
  have b := slow_color_vertex_marginal G x _ _ W hx le_rfl le_rfl d gain
  by_contra! small
  have lt : (∑ z ∈ D, (1+min d (1+(W.filter (G.Adj z)).card))) <
      ∑ _z ∈ D, (d+1) := by
    apply sum_lt_sum
    · intro z _; omega
    · exact ⟨y,mem_filter.mpr ⟨hy,adj⟩,by omega⟩
  rw [sum_const,smul_eq_mul,show D.card = d from hd.symm] at lt
  exact (not_lt_of_ge b) lt
