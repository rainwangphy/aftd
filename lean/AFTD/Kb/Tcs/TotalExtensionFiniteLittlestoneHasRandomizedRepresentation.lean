import AFTD.Prelude
import AFTD.Kb.Tcs.IsTotalExtension
import AFTD.Kb.Tcs.HasRandomizedLittlestoneRepresentation
import AFTD.Kb.Tcs.ClassificationErr
import AFTD.Kb.Tcs.LittlestoneDim
import AFTD.Kb.Tcs.PartialClassIsRealizable

/-!
# total_extension_finite_littlestone_has_randomized_representation

Topic: learning   Node: d03d5e25fedd

Provenance: formalization of a published result. Source: arXiv:2503.15294

If a partial concept class H has a total extension F of finite Littlestone dimension, then H has a randomized Littlestone representation.
-/

/-- A partial concept class admitting a total extension of finite Littlestone dimension has a randomized Littlestone representation. -/
theorem total_extension_finite_littlestone_has_randomized_representation
    {X : Type*} [MeasurableSpace X]
    (H : Set (X → Option Bool)) (F : Set (X → Bool))
    (hext : is_total_extension F H)
    (hdim : littlestone_dim F ≠ ⊤) :
    has_randomized_littlestone_representation H := by
  rcases ENat.ne_top_iff_exists.mp hdim with ⟨d, hd⟩
  refine ⟨d, Unit, (inferInstance : MeasurableSpace Unit), MeasureTheory.Measure.dirac (), ?_, fun _ => F, ?_, ?_⟩
  · infer_instance
  · intro ω
    rw [← hd]
  · intro P hPprob hreal
    rcases hreal with ⟨h, hhH, hP⟩
    rcases hext h hhH with ⟨f, hfF, hagree⟩
    have hzero : P {p : X × Bool | f p.1 ≠ p.2} = 0 := by
      apply MeasureTheory.measure_mono_null _ (MeasureTheory.ae_iff.mp hP)
      intro p hp hcon
      exact hp (hagree p.1 p.2 hcon)
    have hclass : classification_err P f = 0 := by
      simp [classification_err, hzero]
    have hS : {ω : Unit | ∃ g ∈ (fun _ : Unit => F) ω, classification_err P g ≤ 1 / 4} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨f, hfF, by rw [hclass]; norm_num⟩
    constructor
    · rw [hS]
      exact MeasurableSet.univ
    · rw [hS]
      simp
      norm_num
