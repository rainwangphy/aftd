import AFTD.Prelude
import AFTD.Kb.Tcs.FlatWitness
import AFTD.Kb.Tcs.VectorialHasDegreeLeZero

/-!
# flat_witness_zero

Topic: cryptography   Node: 49a9dd73ffac

Provenance: helper lemma. arXiv:2612.07480, Section 2

For any subset S : Set (Fin n → ZMod 2), flat_witness (fun _ => 0) S = 0.
-/

/-- The witness of any subset under the zero function is zero. -/
theorem flat_witness_zero {n m : ℕ} (S : Set (Fin n → ZMod 2)) : flat_witness (fun _ : Fin n → ZMod 2 => (0 : Fin m → ZMod 2)) S = 0 := by first | exact vectorial_has_degree_le_zero | (apply vectorial_has_degree_le_zero <;> assumption) | (apply vectorial_has_degree_le_zero <;> simp_all) | simpa using vectorial_has_degree_le_zero | (simp only [flat_witness] at *; first | exact vectorial_has_degree_le_zero | (apply vectorial_has_degree_le_zero <;> assumption) | (apply vectorial_has_degree_le_zero <;> simp_all) | simpa using vectorial_has_degree_le_zero)
