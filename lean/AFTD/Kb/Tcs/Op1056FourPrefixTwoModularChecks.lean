import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056FourPrefixFiveModularChecks

/-!
# op1056_four_prefix_two_modular_checks

Topic: combinatorics   Node: acbd145c9b61

Provenance: helper lemma.

Except for the four binary factors, every ordered four-factor product whose final recursive inequality fails has a full prefix systematic code of minimum distance three after adding one more alphabet of size one plus the base degree, using a sum check and a weighted modular check with weights one, two and k.
-/

theorem op1056_four_prefix_two_modular_checks :
  ∀ a b c d : ℕ, 2 ≤ a → a ≤ b → b ≤ c → c ≤ d →
    d < a + b + c - 2 → (a, b, c, d) ≠ (2, 2, 2, 2) →
    ∃ m k : ℕ, c ≤ m ∧ m ≤ a + b + c + d - 3 ∧ 2 ≤ k ∧ k < m ∧
      ∀ x y z x' y' z' : ℕ,
        x < a → y < b → z < c → x' < a → y' < b → z' < c →
        (x, y, z) ≠ (x', y', z') →
        2 < hammingDist (![x, y, z, (x+y+z) % d, (x+2*y+k*z) % m] : Fin 5 → ℕ)
          (![x', y', z', (x'+y'+z') % d, (x'+2*y'+k*z') % m] : Fin 5 → ℕ) := by
  intro a b c d ha hab hbc hcd hd hne
  obtain ⟨m, k, hcm, hchoice, hkm, hdist⟩ :=
    op1056_four_prefix_five_modular_checks a b c d ha hab hbc hcd hd hne
  exact ⟨m, k, hcm, by omega, by omega, hkm, hdist⟩
