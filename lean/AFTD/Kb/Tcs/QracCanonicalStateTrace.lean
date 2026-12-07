import AFTD.Prelude
import AFTD.Kb.Tcs.QracCanonicalState
import AFTD.Kb.Tcs.QracCanonicalProjectorIdempotent
import AFTD.Kb.Tcs.QracCliffordGeneratorMulSelf
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.Tcs.QracCanonicalProjector

/-!
# qrac_canonical_state_trace

Topic: quantum   Node: 4a82b8592fb7

Provenance: helper lemma. Sanity lemma for qrac_canonical_state; arXiv:2612.05055 Eq. (21).

For every n ≥ 1 and every x : Fin n → Bool, the trace of qrac_canonical_state n x is 1.
-/

theorem qrac_canonical_state_trace (n : ℕ) (hn : 1 ≤ n) (x : Fin n → Bool) :
    (qrac_canonical_state n x).trace = 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, qrac_canonical_state]
  have h : ∀ y : Fin n → Bool, 2 * qrac_canonical_projector n y x * star (qrac_canonical_projector n y x) =
      2 * (qrac_canonical_projector n x y * qrac_canonical_projector n y x) := by
    intro y; rw [QracCanon.proj_star_symm]; ring
  simp only [h]
  rw [← Finset.mul_sum, ← Matrix.mul_apply, qrac_canonical_projector_idempotent n hn, QracCanon.proj_apply]
  simp [QracCanon.gen_diag]
