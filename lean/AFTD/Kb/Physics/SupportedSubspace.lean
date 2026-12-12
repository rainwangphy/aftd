import AFTD.Prelude

/-!
# supported_subspace

Topic: quantum_mechanics   Node: a0007d8c477d

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III.2, Eq. (19)

The subspace V_D of (F_p^N) x (F_p^N) consists of all pairs (x, z) supported on D in both coordinates (i.e. x_i = z_i = 0 for all i not in D).
-/

/-- The subspace V_D of vectors supported on subset D in both coordinates. -/
def supported_subspace (p N : ℕ) [Fact p.Prime] (D : Finset (Fin N)) :
    Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p)) where
  carrier := { v | ∀ i ∉ D, v.1 i = 0 ∧ v.2 i = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  smul_mem' := by
    intro c a ha i hi
    simp [ha i hi]
