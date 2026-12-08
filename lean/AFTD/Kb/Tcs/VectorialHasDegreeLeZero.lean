import AFTD.Prelude
import AFTD.Kb.Tcs.VectorialHasDegreeLe

/-!
# vectorial_has_degree_le_zero

Topic: cryptography   Node: 3168a75f3dc7

Provenance: helper lemma. arXiv:2612.07480, Section 2

The constant zero function from (Fin n → ZMod 2) to (Fin m → ZMod 2) has algebraic degree at most d for any natural number d.
-/

/-- The zero function has algebraic degree at most d for any d. -/
theorem vectorial_has_degree_le_zero {n m : ℕ} (d : ℕ) : vectorial_has_degree_le (fun _ : Fin n → ZMod 2 => (0 : Fin m → ZMod 2)) d := by
  intro j
  refine ⟨∅, ?_, ?_⟩
  · simp
  · intro x
    simp
