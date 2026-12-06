import AFTD.Prelude
import AFTD.Kb.Tcs.IsBooleanBruhatInterval

/-!
# max_boolean_bruhat_interval_dim

Topic: combinatorics   Node: 06d83c6636e7

Provenance: formalization of a published result. Source: arXiv:2612.04841 Sec 1

The quantity q(n) is the maximum dimension of a Boolean interval in the Bruhat order of Equiv.Perm (Fin n).
-/

/-- The maximum dimension q(n) of a Boolean interval in the Bruhat order of the symmetric group on Fin n. -/
noncomputable def max_boolean_bruhat_interval_dim (n : ℕ) : ℕ :=
  sSup { d : ℕ | ∃ (u v : Equiv.Perm (Fin n)), is_boolean_bruhat_interval u v d }
