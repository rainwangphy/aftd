import AFTD.Prelude
import AFTD.Kb.Tcs.TraceTeachingCoordinateGrid
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# stable_compression_trace_exponential_of_grid_lower

Topic: learning   Node: d4b5c300ea73

Provenance: helper lemma. OP-3800. Conditional application of Theorem 2 in An Exponential Separation Between Stable and Unrestricted Sample Compression, https://hexagonmath.org/2612.04045v1 (2026-12-18). The lower bound is an explicit hypothesis. The helper specializes the refutation to M = 8192 and k = 54.

Assume that for every pair of natural numbers M,k with 2k²+k < M some natural N satisfies that G(M,N) has no stable learner of size k. Then for every natural r some natural N gives a nonempty class G(2^(2r+2),N) with projected no-clash teaching at budget 4r+5 and no stable learner of size 2^r. The grid class G(M,N) consists of the functions f from (Fin M → Fin N) to Bool for which there exists a coordinate j such that x j ≤ y j implies f x ≤ f y for all x,y. Projected no-clash teaching at budget p means that on every finite coordinate subset U separately each distinct restriction to U is assigned at most p points of U, with every two different restrictions disagreeing at a point assigned to one of them. A stable learner of size k assigns one total Boolean prediction to each finite labeled sample. On every sample S realizable by the class it agrees with S, and some C ⊆ S of size at most k keeps the entire prediction fixed on every intermediate sample R with C ⊆ R ⊆ S. Predictions need not belong to the class.
-/

theorem stable_compression_trace_refutation_of_grid_lower
    (h : ∃ N : ℕ, ¬ has_stable_sample_compression (StableChains.grid 8192 N) 54) :
    ¬ (∀ {X : Type} [Fintype X] (H : Set (X → Bool)), H.Nonempty → ∀ p : ℕ,
        has_trace_no_clash_teaching H p → has_stable_sample_compression H (2 * p)) := by
  rintro hall
  obtain ⟨N,hN⟩ := h
  have hn : (StableChains.grid 8192 N).Nonempty :=
    ⟨fun _ => false, ⟨0,by decide⟩, fun _ _ _ => le_rfl⟩
  exact hN (hall _ hn 27 (trace_teaching_coordinate_grid (q := 13) (by decide) N))

theorem stable_compression_trace_exponential_of_grid_lower
    (lower : ∀ M k : ℕ, 2*k*k + k < M →
      ∃ N : ℕ, ¬ has_stable_sample_compression (StableChains.grid M N) k) :
    ∀ r : ℕ, ∃ N : ℕ,
                       let H := StableChains.grid (2^(2*r+2)) N
                       H.Nonempty ∧ has_trace_no_clash_teaching H (4*r+5) ∧
                       ¬ has_stable_sample_compression H (2^r) := by
  intro r
  have hp : 1 ≤ 2^r := Nat.one_le_pow r 2 (by decide)
  have hm : 2*2^r*2^r+2^r < 2^(2*r+2) := by
    rw [two_mul r,pow_add,pow_add]
    nlinarith
  obtain ⟨N,hN⟩ := lower _ _ hm
  refine ⟨N, ⟨fun _ => false, ⟨0,pow_pos (by decide) _⟩, fun _ _ _ => le_rfl⟩,?_, hN⟩
  rw [show 4*r+5 = 2*(2*r+2)+1 by omega]
  exact trace_teaching_coordinate_grid le_rfl N
