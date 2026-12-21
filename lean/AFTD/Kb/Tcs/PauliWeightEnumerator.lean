import AFTD.Prelude
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Wt

/-!
# pauli_weight_enumerator

Topic: information   Node: be2be0f2031c

Provenance: helper lemma. step towards stabilizer_code_hashing_le_threshold

For a submodule $W \le V_n(\mathbb F_2)$, the Pauli weight enumerator $A_W(x) = \sum_{v \in W} x^{\mathrm{wt}(v)}$, where $\mathrm{wt}$ is the number of coordinates at which the Pauli operator is nonidentity.
-/

open scoped BigOperators in
/-- The Pauli weight enumerator A_W(x) = ∑_{v ∈ W} x^{wt v} of a submodule of V n 2. -/
noncomputable def pauli_weight_enumerator {n : ℕ} (W : Submodule (F 2) (V n 2)) (x : ℝ) : ℝ := by
  classical
  exact ∑ v : V n 2, if v ∈ W then x ^ wt v else 0
