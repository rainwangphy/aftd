import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityLengthMersenne
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.StableCompressionOneOfThreeCoordinatePerfectCode
import AFTD.Kb.Tcs.StableCompressionThreeOfSevenCoordinatePerfectCode
import AFTD.Kb.Tcs.NoClashTeachingOfStableSampleCompression
import AFTD.Kb.Tcs.HasStableSampleCompression

/-!
# no_clash_stable_critical_density_below_fifteen

Topic: learning   Node: c011f000c0ad

Provenance: helper lemma. OP-3946, related to arXiv:2612.23478 Lemma 39 and the critical density bound of OP-3800

Let X be finite with n elements, n=2p+1 less than 15 and p a positive natural number. Suppose H is a class of binary words on X with n times 2^n at most (n+1) times H.ncard. Then H admits no-clash teaching with at most p assigned coordinates per member if and only if n equals 3 or 7 and the closed radius-one balls of the omitted words partition the binary cube. Stable sample compression of H of size p is equivalent to the same condition.
-/

theorem no_clash_stable_critical_density_below_fifteen
    {X : Type*} [Fintype X] (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2 * p + 1)
    (hlt : Fintype.card X < 15) (H : Set (X → Bool))
    (hd : Fintype.card X * 2 ^ Fintype.card X ≤ (Fintype.card X + 1) * H.ncard) :
    ((∃ T : (X → Bool) → Finset X, (∀ h ∈ H, (T h).card ≤ p) ∧
        ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) ↔
      (Fintype.card X = 3 ∨ Fintype.card X = 7) ∧
        ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1) ∧
    (has_stable_sample_compression H p ↔
      (Fintype.card X = 3 ∨ Fintype.card X = 7) ∧
        ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1) := by
  classical
  let teach := ∃ T : (X → Bool) → Finset X, (∀ h ∈ H, (T h).card ≤ p) ∧
    ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x
  let goal := (Fintype.card X = 3 ∨ Fintype.card X = 7) ∧
    ∀ w : X → Bool, ∃! c : X → Bool, c ∉ H ∧ hammingDist c w ≤ 1
  have f : teach → goal := by
    intro ht
    obtain ⟨k,hk⟩ := no_clash_teaching_critical_density_length_mersenne p hp hn H hd ht
    have hk4 : k < 4 := by
      by_contra! he
      have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) he
      omega
    obtain ⟨T,hT,hsep⟩ := ht
    refine ⟨?_,no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T hT hsep⟩
    interval_cases k <;> norm_num at hk <;> omega
  have g : goal → has_stable_sample_compression H p := by
    rintro ⟨h3|h7,hcode⟩
    · rw [show p = 1 by omega]
      exact stable_compression_one_of_three_coordinate_perfect_code h3 H hcode
    · rw [show p = 3 by omega]
      exact stable_compression_three_of_seven_coordinate_perfect_code h7 H hcode
  have h : has_stable_sample_compression H p → teach :=
    no_clash_teaching_of_stable_sample_compression H p
  exact ⟨⟨f,h ∘ g⟩,⟨f ∘ h,g⟩⟩
