import AFTD.Prelude
import AFTD.Kb.Tcs.BilinearAATScheme
import AFTD.Kb.Tcs.BilinearAatSchemeIsValid
import AFTD.Kb.Tcs.Trivial1x1AatScheme
import AFTD.Kb.Tcs.BilinearAatSchemeBlockTensor

/-!
# trivial_1x1_aat_scheme_is_valid

Topic: algebraic_complexity   Node: b3ee729dc390

Provenance: helper lemma. folklore

For any commutative ring R, trivial_1x1_aat_scheme R is valid according to bilinear_aat_scheme_is_valid.
-/

/-- The trivial 1x1 block bilinear scheme for A Aᵀ is valid. -/
theorem trivial_1x1_aat_scheme_is_valid (R : Type*) [CommRing R] :
    bilinear_aat_scheme_is_valid (trivial_1x1_aat_scheme R) := by
  intro i j _
  fin_cases i
  fin_cases j
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  fin_cases p1; fin_cases p2; fin_cases q1; fin_cases q2
  simp [bilinear_aat_scheme_block_tensor, trivial_1x1_aat_scheme]
