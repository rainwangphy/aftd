import AFTD.Prelude
import AFTD.Kb.Physics.BipartiteNegativity

/-!
# ccz_flower_randomized_negativity

Topic: quantum_mechanics   Node: 9f6703178c13

Provenance: formalization of a published result. Source: arXiv:2506.20075, Section VIII

For a natural number m representing the number of petals and gate success probability p, ccz_flower_randomized_negativity m p is the bipartite negativity across the central cut separating the central qubit c from the 2m petal qubits a_1, b_1, ..., a_m, b_m in the randomized CCZ flower state, obtained by preparing |+⟩ on all 2m+1 qubits and independently applying each CCZ(c, a_i, b_i) with probability p.
-/

/-- Central-cut bipartite negativity of a randomized CCZ flower state with m petals and gate success probability p. -/
noncomputable def ccz_flower_randomized_negativity (m : ℕ) (p : ℝ) : ℝ := bipartite_negativity (∑ F ∈ Finset.powerset (Finset.univ : Finset (Fin m)),
    ((p ^ F.card * (1 - p) ^ (m - F.card) : ℝ) : ℂ) •
      Matrix.of (fun (x y : Fin 2 × (Fin m → Fin 2 × Fin 2)) =>
        ((1 : ℂ) / (2 : ℂ) ^ (2 * m + 1)) *
        (∏ i ∈ F, if x.1 = 1 ∧ (x.2 i).1 = 1 ∧ (x.2 i).2 = 1 then (-1 : ℂ) else 1) *
        (∏ i ∈ F, if y.1 = 1 ∧ (y.2 i).1 = 1 ∧ (y.2 i).2 = 1 then (-1 : ℂ) else 1)))
