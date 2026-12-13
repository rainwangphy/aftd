import AFTD.Prelude
import AFTD.Kb.Tcs.LineActiveCoordCount

/-!
# is_k_line_free

Topic: combinatorics   Node: 2e6680aa0fc6

Provenance: formalization of a published result. Source: arXiv:2612.00469 Sec. 2

An r-colouring C : (Fin n → Fin t) → Fin r of the discrete hypercube (Fin n → Fin t) is K-line-free if for every combinatorial line l : Combinatorics.Line (Fin t) (Fin n), having active coordinate count satisfying 1 ≤ line_active_coord_count l and line_active_coord_count l ≤ K implies that l is not monochromatic under C (¬ l.IsMono C).
-/

/-- An r-colouring C is K-line-free if every combinatorial line with active coordinate count between 1 and K is not monochromatic under C. -/
def is_k_line_free {n t r : ℕ} (K : ℕ) (C : (Fin n → Fin t) → Fin r) : Prop := ∀ l : Combinatorics.Line (Fin t) (Fin n), 1 ≤ line_active_coord_count l → line_active_coord_count l ≤ K → ¬ l.IsMono C
