import AFTD.Prelude
import AFTD.Kb.Tcs.TraceNoClashTeachingOfStableCompression
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching

/-!
# no_clash_teaching_of_stable_sample_compression

Topic: learning   Node: edf3f2536a7e

Provenance: original. Related work: arXiv:2612.23478

For any finite set X and any concept class H ⊆ (X → Bool), if H admits stable sample compression of size p, then each h ∈ H can be assigned a set T(h) of at most p coordinates such that any distinct g, h ∈ H differ somewhere in T(g) ∪ T(h).
-/

/-- Stable sample compression of size p implies ordinary no-clash teaching of size p. -/
theorem no_clash_teaching_of_stable_sample_compression
    {X : Type*} [Fintype X] (H : Set (X → Bool)) (p : ℕ)
    (hs : has_stable_sample_compression H p) :
    ∃ T : (X → Bool) → Finset X,
      (∀ h ∈ H, (T h).card ≤ p) ∧
      ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x := by
  classical
  have ht := trace_no_clash_teaching_of_stable_compression H p hs
  rcases ht Finset.univ with ⟨T, hTcard, hTsep⟩
  refine ⟨fun h => (T (Finset.univ.restrict h)).image Subtype.val, ?_, ?_⟩
  · intro h hh
    have hmem : Finset.univ.restrict h ∈ Finset.univ.restrict '' H := ⟨h, hh, rfl⟩
    exact le_trans Finset.card_image_le (hTcard _ hmem)
  · intro g hg h hh hne
    have hgh : Finset.univ.restrict g ≠ Finset.univ.restrict h := by
      intro heq
      apply hne
      funext x
      have := congrFun heq ⟨x, Finset.mem_univ x⟩
      simpa [Finset.restrict] using this
    have hgm : Finset.univ.restrict g ∈ Finset.univ.restrict '' H := ⟨g, hg, rfl⟩
    have hhm : Finset.univ.restrict h ∈ Finset.univ.restrict '' H := ⟨h, hh, rfl⟩
    rcases hTsep _ hgm _ hhm hgh with ⟨y, hy, hdiff⟩
    refine ⟨y.1, ?_, ?_⟩
    · rcases hy with hy | hy
      · exact Or.inl (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    · simpa [Finset.restrict] using hdiff
