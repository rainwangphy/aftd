import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorTwoNeighborLayer

/-!
# sum_color_cost_independent_two_neighbor_extension

Topic: combinatorial_games   Node: 344b732aab90

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

For a finite simple graph with an independent set X of vertices each having at most two neighbors outside X, if the slow-color cost on the remaining vertices is at most three halves their number, then the whole graph has slow-color cost at most twice its order.
-/

open Finset in
theorem sum_color_cost_independent_two_neighbor_extension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (hx : G.IsIndepSet (X : Set V))
    (hd : ∀ x ∈ X, ((univ \ X).filter fun y => G.Adj y x).card ≤ 2)
    (core : 2 * sumColorCost.aux G (univ \ X).card (univ \ X) le_rfl ≤ 3 * (univ \ X).card) :
    2 * sumColorCost G ≤ (2+2) * Fintype.card V := by
  classical
  let W : Finset V := univ \ X
  have h := slow_color_two_neighbor_layer G X hx (Fintype.card V) univ
    (by simp) (fun x h => hd x (mem_inter.mp h).2) W.card le_rfl
  rw [univ_inter] at h
  have count : (∑ y ∈ W, (X.filter (G.Adj y)).card) ≤ 2 * X.card := by
    change (∑ y ∈ W, (X.bipartiteAbove G.Adj y).card) ≤ _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    simpa [mul_comm,bipartiteBelow,W] using sum_le_sum hd
  have budget : (∑ y ∈ W, let r := (X.filter (G.Adj y)).card; if r = 0 then 0 else 1+r)
      ≤ W.card + 2 * X.card := by
    have z : (∑ y ∈ W, let r := (X.filter (G.Adj y)).card; if r = 0 then 0 else 1+r)
        ≤ ∑ y ∈ W, (1+(X.filter (G.Adj y)).card) := by
      apply sum_le_sum
      intro y _
      dsimp
      split <;> omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at z
    omega
  have size : W.card + X.card = Fintype.card V := by
    simpa [W] using card_sdiff_add_card_eq_card (subset_univ X)
  change 2 * sumColorCost.aux G (Fintype.card V) univ (by simp) ≤ _
  unfold W at budget size h
  omega
