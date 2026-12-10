import AFTD.Prelude
import AFTD.Kb.Tcs.IsMaximallyEntangled

/-!
# is_maximally_entangled_phase

Topic: quantum   Node: 7c4c28879247

Provenance: helper lemma. arXiv:2612.09574 "Maximally entangled states are non-displaceable in prime-power local dimensions", Lemma 6.1

Multiplying a maximally entangled state ψ on d × d by a complex scalar c of unit modulus (c * star c = 1) yields a maximally entangled state.
-/

/-- Multiplying a maximally entangled state by a phase factor preserves maximal entanglement. -/
theorem is_maximally_entangled_phase {d : Type*} [Fintype d] [DecidableEq d]
    (ψ : d × d → ℂ) (hψ : is_maximally_entangled ψ) (c : ℂ) (hc : c * star c = 1) :
    is_maximally_entangled (c • ψ) := by
  unfold is_maximally_entangled at *
  have h_eq : (Matrix.of fun i i' => ∑ j, (c • ψ) (i, j) * star ((c • ψ) (i', j))) =
      Matrix.of fun i i' => ∑ j, ψ (i, j) * star (ψ (i', j)) := by
    apply Matrix.ext
    intro i i'
    simp only [Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : (c • ψ) (i, j) = c * ψ (i, j) := rfl
    have h2 : (c • ψ) (i', j) = c * ψ (i', j) := rfl
    rw [h1, h2, star_mul']
    calc
      c * ψ (i, j) * (star c * star (ψ (i', j))) = (c * star c) * (ψ (i, j) * star (ψ (i', j))) := by ring
      _ = 1 * (ψ (i, j) * star (ψ (i', j))) := by rw [hc]
      _ = ψ (i, j) * star (ψ (i', j)) := by ring
  rw [h_eq]
  exact hψ
