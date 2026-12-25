import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridChar2FieldSizes

/-!
# mr_grid_q2

Topic: information   Node: 0cf638cc0c1c

Provenance: formalization of a published result. Source: scout/2612-39280-an-unbounded-characteristic-gap-for-maximally-recoverable-g.md:116

The minimum field size $q_2(m, n, 1, 1, 1)$ among finite fields of characteristic 2 that admit a maximally recoverable grid code for topology $T_{m \times n}(1, 1, 1)$, defined as the infimum of the admissible field sizes.
-/

/-- The minimum field size q_2(m, n, 1, 1, 1) of a characteristic 2 field admitting an MR grid code. -/
noncomputable def mr_grid_q2 (m n : ℕ) : ℕ :=
  sInf (mr_grid_char2_field_sizes m n)
