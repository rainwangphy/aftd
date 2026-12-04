import AFTD.Prelude
import AFTD.Kb.Physics.BipartiteNegativity

/-!
# k2m_randomized_negativity

Topic: quantum_mechanics   Node: 410d6c3e90e3

Provenance: formalization of a published result. Source: arXiv:2506.20075 Section II

For a natural number m and edge success probability p, k2m_randomized_negativity m p is the bipartite negativity across the cut separating the two degree-m center qubits from the m environment qubits in the randomized graph state of K_{2,m}, obtained by preparing |+⟩ on all m+2 qubits and independently applying each of the 2m controlled-Z gates with probability p.
-/

/-- Bipartite negativity of the randomized graph state of K_{2,m} across the two-center cut. -/
noncomputable def k2m_randomized_negativity (m : ℕ) (p : ℝ) : ℝ := bipartite_negativity (∑ F ∈ Finset.powerset (Finset.univ : Finset (Fin 2 × Fin m)),
    ((p ^ F.card * (1 - p) ^ (2 * m - F.card) : ℝ) : ℂ) •
      Matrix.of (fun (x y : (Fin 2 → Fin 2) × (Fin m → Fin 2)) =>
        ((1 : ℂ) / (2 : ℂ) ^ (m + 2)) *
        (∏ e ∈ F, if x.1 e.1 = 1 ∧ x.2 e.2 = 1 then (-1 : ℂ) else 1) *
        (∏ e ∈ F, if y.1 e.1 = 1 ∧ y.2 e.2 = 1 then (-1 : ℂ) else 1)))
