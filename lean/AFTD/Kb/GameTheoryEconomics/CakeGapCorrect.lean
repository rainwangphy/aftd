import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.CakePieceValue

/-!
# cake_gap_correct

Topic: fair_division   Node: bebdaf773617

Provenance: helper lemma. OP-4191, IN-2663, session 6. Experiments 76259, 76264. Compare Theorem 5 in https://arxiv.org/abs/1811.10859 on approximation with fragmented shares and https://arxiv.org/abs/2311.02075 for four-agent connected approximation. Uses the exact real secretive partition step in cake_secretive_field_partition. No polynomial running time is claimed.

On a cake profile representing a normalized gap, the protocol must give each recipient exactly one of the consecutive cells covering it. Agent i values recipient j's final award at the given main value W i j plus its gap weight g i times the value of j's cell. Each agent must weakly prefer its own final award under every legal run, including every possible cut response.
-/

def cake_gap_correct {N : ℕ} (W : Fin N → Fin N → ℝ) (g : Fin N → ℝ)
    (μ : Fin N → MeasureTheory.Measure ℝ) : RwCakeProtocol N → Prop
  | .leaf k t o => k = N ∧ Function.Bijective o ∧ t 0 = 0 ∧ t k = 1 ∧
    (∀ j < k, t j ≤ t (j+1)) ∧ ∀ i j,
    W i j + g i * cake_piece_value μ k t o i j ≤ W i i + g i * cake_piece_value μ k t o i i
  | .eval i x y next => cake_gap_correct W g μ (next ((μ i).real (Set.Icc x y)))
  | .cut i x a next =>
    (∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) = a →
      cake_gap_correct W g μ (next (some y))) ∧
    ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ a) →
      cake_gap_correct W g μ (next none))
