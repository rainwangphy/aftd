import AFTD.Prelude
import AFTD.Kb.Tcs.HasStar

/-!
# has_star_zero_iff_nonempty

Topic: learning   Node: e1edcd2f8c16

Provenance: helper lemma. arXiv:2612.37345 Shattering, Stars, and Thresholds, Section 1.1

A concept class H contains a star of order 0 if and only if H is nonempty.
-/

/-- A concept class contains a star of order 0 if and only if it is nonempty. -/
theorem has_star_zero_iff_nonempty {X : Type*} (H : Set (X → Bool)) : has_star H 0 ↔ H.Nonempty := by
  constructor
  · rintro ⟨h0, h0_in, _⟩
    exact ⟨h0, h0_in⟩
  · rintro ⟨h0, h0_in⟩
    exact ⟨h0, h0_in, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
