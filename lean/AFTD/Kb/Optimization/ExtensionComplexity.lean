import AFTD.Prelude
import AFTD.Kb.Optimization.PolyhedralExtension

/-!
# extension_complexity

Topic: integer_programming   Node: 1cef910e4b62

Provenance: formalization of a published result. Source: arXiv:2612.14834 Section 2.2

The extension complexity xc(P) of a subset P of ℝ^m is the infimum of the sizes r of polyhedral extensions of P.
-/

/-- The extension complexity xc(P) is the minimum size of a polyhedral extension of P. -/
noncomputable def extension_complexity {m : ℕ} (P : Set (Fin m → ℝ)) : ℕ := sInf {r : ℕ | Nonempty (PolyhedralExtension P r)}
