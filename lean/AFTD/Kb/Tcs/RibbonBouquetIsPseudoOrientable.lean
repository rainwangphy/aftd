import AFTD.Prelude
import AFTD.Kb.Tcs.RibbonBouquetCutsSeparate

/-!
# ribbon_bouquet_is_pseudo_orientable

Topic: graphs   Node: ba1e7140e26b

Provenance: formalization of a published result. Source: arXiv:2612.07362, Excluded Minors for Pseudo-Orientable Ribbon Graphs, Definition 2.1

For a function w : Fin (2 * n) → Fin n and a twisting vector t : Fin n → ZMod 2, ribbon_bouquet_is_pseudo_orientable w t asserts that there exist cut indices i, j : Fin (2 * n + 1) such that for all e : Fin n, t e = 1 if and only if ribbon_bouquet_cuts_separate w i j e.
-/

/-- A ribbon bouquet B(w, t) is pseudo-orientable if there exist cuts separating twisted edges and not separating untwisted edges. -/
def ribbon_bouquet_is_pseudo_orientable {n : ℕ} (w : Fin (2 * n) → Fin n) (t : Fin n → ZMod 2) : Prop := ∃ (i j : Fin (2 * n + 1)), ∀ e : Fin n,
    (t e = 1 ↔ ribbon_bouquet_cuts_separate w i j e)
