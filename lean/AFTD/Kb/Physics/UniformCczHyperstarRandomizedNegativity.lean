import AFTD.Prelude
import AFTD.Kb.Physics.BipartiteNegativity

/-!
# uniform_ccz_hyperstar_randomized_negativity

Topic: quantum_mechanics   Node: 263ce143a1e3

Provenance: original. Related work: arXiv:2506.20075: Randomized hypergraph states and their entanglement properties, Section V

For an integer m representing the hyperstar branch size and gate success probability p, uniform_ccz_hyperstar_randomized_negativity m p is the bipartite negativity across the central cut separating the central qubit c and branch qubits a_1, ..., a_m from branch qubits b_1, ..., b_m in the randomized CCZ hyperstar state, obtained by preparing |+⟩ on all 2m+1 qubits and independently applying each of the m^2 CCZ(c, a_i, b_j) gates with probability p.
-/

/-- Central-cut bipartite negativity of the randomized uniform CCZ hyperstar state on 2m+1 qubits. -/
noncomputable def uniform_ccz_hyperstar_randomized_negativity (m : ℕ) (p : ℝ) : ℝ := bipartite_negativity (∑ F ∈ Finset.powerset (Finset.univ : Finset (Fin m × Fin m)),
    ((p ^ F.card * (1 - p) ^ (m ^ 2 - F.card) : ℝ) : ℂ) •
      Matrix.of (fun (x y : (Fin 2 × (Fin m → Fin 2)) × (Fin m → Fin 2)) =>
        ((1 : ℂ) / (2 : ℂ) ^ (2 * m + 1)) *
        (∏ e ∈ F, if x.1.1 = 1 ∧ x.1.2 e.1 = 1 ∧ x.2 e.2 = 1 then (-1 : ℂ) else 1) *
        (∏ e ∈ F, if y.1.1 = 1 ∧ y.1.2 e.1 = 1 ∧ y.2 e.2 = 1 then (-1 : ℂ) else 1)))
