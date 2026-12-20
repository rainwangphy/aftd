import AFTD.Prelude

/-!
# zmod_double_hom

Topic: elementary_number_theory   Node: c6d375038cee

Provenance: helper lemma. step towards cross_number_invariant_upper_bound_power_of_two

The injective additive homomorphism ZMod m -> ZMod (2*m) induced by multiplication by 2.
-/

/-- Multiplication by 2 from ZMod m to ZMod (2*m), built with ZMod.lift. -/
noncomputable def zmod_double_hom (m : ℕ) : ZMod m →+ ZMod (2 * m) := (ZMod.lift m) ⟨(zmultiplesHom (ZMod (2 * m))) (2 : ZMod (2 * m)), by
    rw [zmultiplesHom_apply, zsmul_eq_mul]
    have h2 : ((m : ℤ) : ZMod (2 * m)) = ((m : ℕ) : ZMod (2 * m)) := by push_cast; ring
    rw [h2]
    have h3 : ((m : ℕ) : ZMod (2 * m)) * 2 = ((m * 2 : ℕ) : ZMod (2 * m)) := by push_cast; ring
    rw [h3, Nat.mul_comm m 2, ZMod.natCast_self]⟩
