import AFTD.Prelude
import AFTD.Kb.Tcs.StarNumber
import AFTD.Kb.Tcs.HasStar

/-!
# star_number_singleton

Topic: learning   Node: aaf62018a953

Provenance: helper lemma. arXiv:2612.37345 Shattering, Stars, and Thresholds, Section 1.1

A singleton concept class has star number 0.
-/

/-- A concept class consisting of a single concept has star number 0. -/
theorem star_number_singleton {X : Type*} (h : X → Bool) : star_number ({h} : Set (X → Bool)) = 0 := by
  dsimp [star_number]
  apply le_antisymm _ bot_le
  apply iSup_le
  intro q
  apply iSup_le
  intro ⟨h0, h0_in, x, rays, h_rays, h_inj, h_diff⟩
  by_cases hq0 : q = 0
  · subst hq0
    rfl
  · have h0_eq : h0 = h := h0_in
    have h_ray_eq : rays ⟨0, Nat.pos_of_ne_zero hq0⟩ = h := h_rays ⟨0, Nat.pos_of_ne_zero hq0⟩
    have h_ne := (h_diff ⟨0, Nat.pos_of_ne_zero hq0⟩ ⟨0, Nat.pos_of_ne_zero hq0⟩).mpr rfl
    rw [h0_eq, h_ray_eq] at h_ne
    exact (h_ne rfl).elim
