import AFTD.Prelude
import AFTD.Kb.Physics.BipartiteNegativity

/-!
# complete_bipartite_randomized_negativity

Topic: quantum_mechanics   Node: ecebbba63da0

Provenance: original. Related work: OP-2910

For a natural number m and edge success probability p, complete_bipartite_randomized_negativity m p is the bipartite negativity across the balanced parts of the randomized graph state of K_{m,m}, obtained by independently applying each of the m^2 controlled-Z gates to |+⟩^{⊗ 2m} with probability p.
-/

/-- The bipartite negativity of the randomized graph state of K_{m,m} under independent edge success probability p. -/
noncomputable def complete_bipartite_randomized_negativity (m : ℕ) (p : ℝ) : ℝ := bipartite_negativity (∑ F ∈ Finset.powerset (Finset.univ : Finset (Fin m × Fin m)),
    ((p ^ F.card * (1 - p) ^ (m ^ 2 - F.card) : ℝ) : ℂ) •
      Matrix.of (fun (x y : (Fin m → Fin 2) × (Fin m → Fin 2)) =>
        ((1 / (2 : ℂ) ^ m) * ∏ e ∈ F, if x.1 e.1 = 1 ∧ x.2 e.2 = 1 then (-1 : ℂ) else 1) *
        star ((1 / (2 : ℂ) ^ m) * ∏ e ∈ F, if y.1 e.1 = 1 ∧ y.2 e.2 = 1 then (-1 : ℂ) else 1)))
