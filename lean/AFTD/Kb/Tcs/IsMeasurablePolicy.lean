import AFTD.Prelude
import AFTD.Kb.Tcs.BoundedMemoryPolicy

/-!
# IsMeasurablePolicy

Topic: online_algorithms   Node: 1da1204a2ffb

Provenance: helper lemma. step towards universal_prophet_bounded_memory_retention

A bounded-memory policy P : BoundedMemoryPolicy n B is IsMeasurablePolicy if for every state s, step t and label i, the map value ↦ P.transition s t i value and the map value ↦ P.accept s t i value are Borel measurable as functions NNReal → NNReal, respectively NNReal → ℝ.
-/

/-- Measurability (in the realized value) of the transition map and the acceptance-probability map of a bounded-memory policy. -/
def IsMeasurablePolicy {n B : ℕ} (P : BoundedMemoryPolicy n B) : Prop := (∀ (s : Fin (2 ^ B)) (t i : Fin n), Measurable (fun v : NNReal => P.transition s t i v)) ∧
    (∀ (s : Fin (2 ^ B)) (t i : Fin n), Measurable (fun v : NNReal => P.accept s t i v))
