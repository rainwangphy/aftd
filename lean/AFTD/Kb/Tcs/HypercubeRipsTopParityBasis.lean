import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeRipsSection
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.HypercubeRipsSectionCard
import AFTD.Kb.Tcs.HypercubeRipsSectionMaxFaceCard
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.Tcs.HypercubeRipsBasisOfStarGeneration
import AFTD.Kb.Tcs.HypercubeRipsStarOfPairGeneration
import AFTD.Kb.Tcs.HypercubeRipsPairGeneration

/-!
# hypercube_rips_top_parity_basis

Topic: combinatorics   Node: 592919ee8d41

Provenance: original. Related work: knowledgebase (OP-4251); arXiv:2212.05871; Adams-Virk (2020)

Let n > r ≥ 3, let Y ⊆ {0,1}ⁿ, let K be a field, and fix a linear order on {0,1}ⁿ. Let X be the Vietoris–Rips complex of subsets of Y with Hamming diameter at most r, and let d = 2^r - 1. Then there exists an assignment of a non-zero d-cycle z(S) supported on the Vietoris–Rips complex of S for each section S wholly contained in Y, such that: (1) these fundamental cycles are linearly independent modulo boundaries in X (any linear combination of the z(S) that equals the simplicial boundary of a (d+1)-chain in X must have all coefficients equal to zero), and (2) they span all d-cycles of X modulo boundaries (for every d-cycle c of X, there exists a linear combination of the fundamental cycles z(S) such that the difference c - ∑ a_S z(S) is the simplicial boundary of some (d+1)-chain in X).
-/

open scoped Classical in
/-- Top homology parity basis conjecture (OP-4251): fundamental cycles of sections form a basis of reduced H_{2^r-1}. -/
theorem hypercube_rips_top_parity_basis (n r : ℕ) (hr : 3 ≤ r) (hn : r < n)
    (Y : Finset (Fin n → Bool)) (K : Type*) [Field K]
    [LinearOrder (Fin n → Bool)] :
    let X := (cube_rips_faces n r).filter (fun F => F ⊆ Y)
    let d := 2 ^ r - 1
    let sections := {S : Finset (Fin n → Bool) | is_hypercube_rips_section n r S ∧ S ⊆ Y}
    ∃ z : Finset (Fin n → Bool) → (Finset (Fin n → Bool) → K),
      (∀ S ∈ sections,
        (∀ s, z S s ≠ 0 → s ∈ (cube_rips_faces n r).filter (fun F => F ⊆ S) ∧ s.card = d + 1) ∧
        (∀ τ, τ.card = d → simplicial_boundary (z S) τ = 0) ∧
        z S ≠ 0) ∧
      (∀ (a : Finset (Fin n → Bool) → K) (ha_supp : ∀ S, a S ≠ 0 → S ∈ sections),
        ((∀ s, (Finset.univ.sum fun S => a S * z S s) ≠ 0 → s ∈ X ∧ s.card = d + 1) ∧
         ∃ b : Finset (Fin n → Bool) → K, (∀ s, b s ≠ 0 → s ∈ X ∧ s.card = d + 2) ∧
           ∀ τ, τ.card = d + 1 → Finset.univ.sum (fun S => a S * z S τ) = simplicial_boundary b τ) →
        ∀ S, a S = 0) ∧
      (∀ c : Finset (Fin n → Bool) → K,
        (∀ s, c s ≠ 0 → s ∈ X ∧ s.card = d + 1) ∧
        (∀ τ, τ.card = d → simplicial_boundary c τ = 0) →
        ∃ a : Finset (Fin n → Bool) → K,
          (∀ S, a S ≠ 0 → S ∈ sections) ∧
          (∀ s, (c s - Finset.univ.sum fun S => a S * z S s) ≠ 0 → s ∈ X ∧ s.card = d + 1) ∧
          ∃ b : Finset (Fin n → Bool) → K, (∀ s, b s ≠ 0 → s ∈ X ∧ s.card = d + 2) ∧
            ∀ τ, τ.card = d + 1 → c τ - Finset.univ.sum (fun S => a S * z S τ) = simplicial_boundary b τ) := by
  exact hypercube_rips_basis_of_star_generation n r hr hn Y K
    (hypercube_rips_star_of_pair_generation n r hr hn K
      (hypercube_rips_pair_generation n r hr hn K))
