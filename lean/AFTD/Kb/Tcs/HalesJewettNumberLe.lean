import AFTD.Prelude
import AFTD.Kb.Tcs.HalesJewettNumber

/-!
# hales_jewett_number_le

Topic: combinatorics   Node: aa5bbb8feb8d

Provenance: helper lemma. folklore

If every r-colouring of (Fin N → Fin t) contains a monochromatic combinatorial line for some N ≥ 1, then the Hales-Jewett number HJ(t, r) is at most N.
-/

/-- Any dimension N ≥ 1 for which every r-colouring has a monochromatic combinatorial line upper bounds HJ(t, r). -/
theorem hales_jewett_number_le {t r N : ℕ} (hN : 1 ≤ N) (h : ∀ C : (Fin N → Fin t) → Fin r, ∃ l : Combinatorics.Line (Fin t) (Fin N), l.IsMono C) : hales_jewett_number t r ≤ N := by
  exact Nat.sInf_le ⟨hN, h⟩
