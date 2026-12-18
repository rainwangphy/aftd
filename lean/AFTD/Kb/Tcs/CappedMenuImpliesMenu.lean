import AFTD.Prelude
import AFTD.Kb.Tcs.HasCappedStableCompressionMenu
import AFTD.Kb.Tcs.HasStableMenuCompression
import AFTD.Kb.Tcs.IsRealizableSample

/-!
# capped_menu_implies_menu

Topic: learning   Node: 659cbccaccce

Provenance: helper lemma. folklore

If a binary concept class H admits a menu of m prediction rules with per-rule cap c and total certificate size at most w on every realizable sample, then it admits a menu of m prediction rules with total certificate size at most w.
-/

/-- A capped stable compression menu implies a stable compression menu with the same number of rules and total bound. -/
theorem capped_menu_implies_menu {X : Type*} (H : Set (X → Bool)) (m c w : ℕ)
    (h : has_capped_stable_compression_menu H m c w) :
    has_stable_menu_compression H m w := by
  rcases h with ⟨A, hA⟩
  use A
  intro S hS
  rcases hA S hS with ⟨hext, C, hC, hsum, hstab⟩
  exact ⟨hext, C, fun j => (hC j).1, hsum, hstab⟩
