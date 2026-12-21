import AFTD.Prelude
import AFTD.Kb.Tcs.VertexWeightedBurningNumber
import AFTD.Kb.Tcs.DirectedWeightedDist
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op_3811_partial_unit

Topic: graphs   Node: d539f523b23d

Provenance: formalization of a published result. Source: arXiv:2612.24508 Question 5.2

For any simple graph G on the single-vertex type Unit and any transmission delays w with maximum delay w_max ∈ {2, 3, 4}, the vertex-weighted burning number of G satisfies bw(G) ≤ ⌈√(1 · w_max)⌉.
-/

/-- The order 1 base case of OP-3811: on the single-vertex type Unit, the vertex-weighted burning number is at most ⌈√(1 · w_max)⌉ for any w_max ∈ {2, 3, 4}. -/
theorem op_3811_partial_unit
    (G : SimpleGraph Unit)
    (w_max : ℕ+) (hw_max : w_max ∈ ({2, 3, 4} : Set ℕ+))
    (w : Unit → ℕ+) (hw : ∀ v, w v ≤ w_max) :
    vertex_weighted_burning_number G w ≤ Nat.ceil (Real.sqrt (Fintype.card Unit * (w_max : ℕ))) := by
  have _ := hw_max
  have _ := hw
  have h1 : vertex_weighted_burning_number G w ≤ 1 := by
    unfold vertex_weighted_burning_number
    apply Nat.sInf_le
    dsimp
    refine ⟨fun _ => (), fun v => ?_⟩
    refine ⟨0, ?_⟩
    have hdist : directed_weighted_dist G w () v ≤ 0 := by
      cases v
      unfold directed_weighted_dist
      have h := iInf_le (fun (p : G.Walk () ()) => (((p.support.dropLast.map (fun x => (w x : ℕ))).sum : ℕ) : ℕ∞)) (SimpleGraph.Walk.nil)
      simp only [SimpleGraph.Walk.support_nil, List.dropLast_singleton, List.map_nil, List.sum_nil,
        Nat.cast_zero] at h
      exact h
    exact hdist.trans (by norm_num)
  have h2 : 1 ≤ Nat.ceil (Real.sqrt (Fintype.card Unit * (w_max : ℕ))) := by
    rw [Nat.one_le_ceil_iff]
    apply Real.sqrt_pos.mpr
    positivity
  exact h1.trans h2
