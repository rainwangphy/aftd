import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridCode

/-!
# mr_grid_char2_field_sizes

Topic: information   Node: 2d30f016af29

Provenance: formalization of a published result. Source: scout/2612-39280-an-unbounded-characteristic-gap-for-maximally-recoverable-g.md:116

The set of cardinalities $q$ of finite fields of characteristic 2 over which there exists a maximally recoverable grid code matrix for topology $T_{m \times n}(1, 1, 1)$.
-/

/-- The set of field sizes of finite fields of characteristic 2 that admit an MR grid code for T_{m x n}(1, 1, 1). -/
def mr_grid_char2_field_sizes (m n : ℕ) : Set ℕ :=
  { q : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2),
      Fintype.card F = q ∧ ∃ Λ : Fin m → Fin n → F, mr_grid_code m n Λ }
