import AFTD.Prelude
import AFTD.Kb.Tcs.IsProperCrossingAt

/-!
# is_proper_crossing_at_axes

Topic: graphs   Node: bc6fbc4cefa7

Provenance: helper lemma. sanity lemma for the thrackle definitions used to state OP-3126 (arXiv:2612.06932 (Decagon pairs and an improved upper bound for thrackleable graphs))

The segments {q | q.2 = 0 ∧ |q.1| ≤ 1} and {q | q.1 = 0 ∧ |q.2| ≤ 1} of the coordinate axes cross properly at the origin.
-/

theorem is_proper_crossing_at_axes :
    IsProperCrossingAt {q : ℝ × ℝ | q.2 = 0 ∧ |q.1| ≤ 1} {q : ℝ × ℝ | q.1 = 0 ∧ |q.2| ≤ 1} (0, 0) := by
  have hS : IsOpen {q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1} := by
    have h1 : IsOpen {q : ℝ × ℝ | |q.1| < 1} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have h2 : IsOpen {q : ℝ × ℝ | |q.2| < 1} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have h12 : {q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1} = {q : ℝ × ℝ | |q.1| < 1} ∩ {q : ℝ × ℝ | |q.2| < 1} := by
      ext q; simp
    rw [h12]; exact h1.inter h2
  refine ⟨OpenPartialHomeomorph.ofSet _ hS, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · ext ⟨x, y⟩
    simp only [OpenPartialHomeomorph.ofSet_source, OpenPartialHomeomorph.ofSet_apply, Set.image_id,
      Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hy, -⟩, hx, -⟩; exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩; exact ⟨⟨hy, hx.le⟩, hx, by simp [hy]⟩
  · ext ⟨x, y⟩
    simp only [OpenPartialHomeomorph.ofSet_source, OpenPartialHomeomorph.ofSet_apply, Set.image_id,
      Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hx, -⟩, -, hy⟩; exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩; exact ⟨⟨hx, hy.le⟩, by simp [hx], hy⟩
