import AFTD.Prelude

/-!
# op_4125_profile_third_property

Topic: combinatorics   Node: a80decd6b78c

Provenance: helper lemma. step towards op_4125_diameter_two_shattered_set_log_lower_bound

A family of vertex profiles f : Fin N → (Fin k → Fin 3) → Fin 3 has the third-profile property if any two distinct profiles are either pointwise different or admit a third profile differing from both at every argument.
-/

/-- The third-profile property: any two distinct profiles are pointwise different or have a common pointwise-different profile. -/
def op_4125_profile_third_property {k N : ℕ} (f : Fin N → (Fin k → Fin 3) → Fin 3) : Prop := ∀ u v : Fin N, u ≠ v →
    (∀ b : Fin k → Fin 3, f u b ≠ f v b) ∨
    ∃ w : Fin N, (∀ b : Fin k → Fin 3, f w b ≠ f u b) ∧ (∀ b : Fin k → Fin 3, f w b ≠ f v b)
