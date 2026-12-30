import AFTD.Prelude
import AFTD.Kb.Tcs.HasRandomizedLittlestoneRepresentation
import AFTD.Kb.Tcs.LittlestoneDim
import AFTD.Kb.Tcs.LittlestoneDimSingleton
import AFTD.Kb.Tcs.ClassificationErr
import AFTD.Kb.Tcs.PartialClassIsRealizable

/-!
# empty_partial_class_has_randomized_littlestone_rep

Topic: learning   Node: 478cd2e48701

Provenance: helper lemma. folklore

The empty partial concept class has a randomized Littlestone representation (with dimension 0).
-/

/-- The empty partial concept class has a randomized Littlestone representation. -/
theorem empty_partial_class_has_randomized_littlestone_rep
    {X : Type*} [MeasurableSpace X] :
    has_randomized_littlestone_representation (X := X) ∅ := by
  dsimp [has_randomized_littlestone_representation]
  refine ⟨0, Unit, inferInstance, MeasureTheory.Measure.dirac (), inferInstance, fun _ => {fun _ => false}, ?_, ?_⟩
  · intro ω
    rw [littlestone_dim_singleton]
    exact le_rfl
  · intro P _ hP
    obtain ⟨h, hh, _⟩ := hP
    exact False.elim hh
