import AFTD.Prelude
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.NoClashTeachingOfStableSampleCompression
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.StableCompressionOneOfThreeCoordinatePerfectCode
import AFTD.Kb.Tcs.StableCompressionThreeOfSevenCoordinatePerfectCode

/-!
# no_clash_stable_critical_density_equivalence_three_seven

Topic: learning   Node: a0de19bc6257

Provenance: original. Related work: Related work: arXiv:2612.23478 (stable sample compression, condition (23)) and arXiv:2205.02792 (no-clash teaching). This is OP-3946 restricted to 3 and 7 coordinates.

Let X be a finite type (any universe) with Fintype.card X = n, where n = 3 or n = 7, let p be a natural number with n = 2p + 1, and let H be a set of functions X → Bool with n · 2^n ≤ (n + 1) · |H|, where |H| is H.ncard. Then both of the following equivalences hold (a conjunction). First: there is a map T : (X → Bool) → Finset X such that (T h).card ≤ p for every h in H, and for all g, h in H with g ≠ h there is x in T g or in T h with g x ≠ h x, if and only if for every w : X → Bool there is exactly one c : X → Bool with c ∉ H and hammingDist c w ≤ 1. Second: has_stable_sample_compression H p holds if and only if for every w : X → Bool there is exactly one c : X → Bool with c ∉ H and hammingDist c w ≤ 1.
-/

theorem no_clash_stable_critical_density_equivalence_three_seven
    {X : Type*} [Fintype X] (p : ℕ) (hn : Fintype.card X = 2 * p + 1)
    (hs : Fintype.card X = 3 ∨ Fintype.card X = 7) (H : Set (X → Bool))
    (hd : Fintype.card X * 2 ^ Fintype.card X ≤ (Fintype.card X + 1) * H.ncard) :
    ((∃ T : (X → Bool) → Finset X, (∀ h ∈ H, (T h).card ≤ p) ∧
        ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) ↔
      ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1) ∧
    (has_stable_sample_compression H p ↔
      ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1) := by
  classical
  have h1 : (∃ T : (X → Bool) → Finset X, (∀ h ∈ H, (T h).card ≤ p) ∧
      ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) →
      ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1 := by
    rintro ⟨T, h1, h2⟩
    exact no_clash_teaching_critical_density_omitted_perfect_code p (by omega) hn H hd T h1 h2
  have h2 : (∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1) →
      has_stable_sample_compression H p := by
    intro hc
    rcases hs with h | h
    · obtain rfl : p = 1 := by omega
      exact stable_compression_one_of_three_coordinate_perfect_code h H hc
    · obtain rfl : p = 3 := by omega
      exact stable_compression_three_of_seven_coordinate_perfect_code h H hc
  have h3 := no_clash_teaching_of_stable_sample_compression H p
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h1 (h3 h), h2⟩⟩
