import AFTD.Prelude
import AFTD.Kb.Tcs.VertexWeightedBurningNumber
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# vertex_weighted_burning_number_attained

Topic: graphs   Node: 9afb84f5c4aa

Provenance: helper lemma. Attainment for the counterexamples in OP-3811, arXiv:2612.24508 Question 5.2.

On any finite simple graph with positive integer delays, there is a covering schedule of length equal to the vertex-weighted burning number.
-/

theorem vertex_weighted_burning_number_attained {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ+) :
    let B := vertex_weighted_burning_number G w
    ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B,
      directed_weighted_dist G w (x i) v ≤ (B - 1 - i.val : ℕ∞) := by
  classical
  refine Nat.sInf_mem (s := {B : ℕ | ∃ x : Fin B → V, ∀ v : V, ∃ i : Fin B,
    directed_weighted_dist G w (x i) v ≤ (B - 1 - i.val : ℕ∞)}) ?_
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, e.symm, fun v => ⟨e v, ?_⟩⟩
  rw [e.symm_apply_apply]
  unfold directed_weighted_dist
  exact iInf_le_of_le (.nil : G.Walk v v) (by simp)
