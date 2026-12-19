import AFTD.Prelude
import AFTD.Kb.Tcs.StableCompressionTraceExponentialOfGridLower
import AFTD.Kb.Tcs.StableCompressionGridLower
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching

/-!
# not_stable_compression_le_two_mul_trace_no_clash_teaching

Topic: learning   Node: 0dcbdbbd9fae

Provenance: formalization of a published result. Source: An Exponential Separation Between Stable and Unrestricted Sample Compression, https://hexagonmath.org/2612.04045v1 (2026-12-18), Section 1, page 5, explicitly answering OP-3800 via Theorem 2. This is the factor-two refutation on finite types in the base universe.

It is false that for every finite type X in the base universe, every nonempty set H of functions X → Bool and every natural number p, projected no-clash teaching of H at budget p implies existence of a stable learner for H of size 2p. Projected no-clash teaching at budget p means that on every finite coordinate subset U separately each distinct restriction to U is assigned at most p points of U, with every two different restrictions disagreeing at a point assigned to one of them. A stable learner of size k assigns one total Boolean prediction to each finite labeled sample. On every sample S realizable by the class it agrees with S, and some C ⊆ S of size at most k keeps the entire prediction fixed on every intermediate sample R with C ⊆ R ⊆ S. Predictions need not belong to the class.
-/

theorem not_stable_compression_le_two_mul_trace_no_clash_teaching :
    ¬ (∀ {X : Type} [Fintype X] (H : Set (X → Bool)), H.Nonempty → ∀ p : ℕ,
        has_trace_no_clash_teaching H p → has_stable_sample_compression H (2 * p)) := by
  apply stable_compression_trace_refutation_of_grid_lower
  exact stable_compression_grid_lower (by decide)
