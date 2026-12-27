import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeRipsSection
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.SimplicialBoundary

/-!
# hypercube_rips_star_generation

Topic: combinatorics   Node: fa6854e976f8

Provenance: helper lemma. Step toward OP-4251, hypercube_rips_top_parity_basis. Proposed here.

For every system z of cycles with full support on the 2^r-vertex Rips faces of each section, for every vertex v, every chain c on 2^r-vertex faces whose boundary vanishes at ridges through v agrees on all 2^r-vertex sets through v with a combination of z(S) for sections containing v plus a boundary of a chain on (2^r+1)-vertex faces.
-/

open scoped Classical in
def hypercube_rips_star_generation (n r : ℕ) (K : Type*) [Field K] [LinearOrder (Fin n → Bool)] : Prop :=
  ∀ z : Finset (Fin n → Bool) → Finset (Fin n → Bool) → K,
    (∀ S, is_hypercube_rips_section n r S →
      (∀ F, z S F ≠ 0 ↔ F ⊆ S ∧ F.card = 2 ^ r ∧ F ∈ cube_rips_faces n r) ∧
      ∀ τ : Finset (Fin n → Bool), τ.card = 2 ^ r - 1 → simplicial_boundary (z S) τ = 0) →
    ∀ (v : Fin n → Bool) (c : Finset (Fin n → Bool) → K),
      (∀ s, c s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r) →
      (∀ τ : Finset (Fin n → Bool), v ∈ τ → τ.card = 2 ^ r - 1 → simplicial_boundary c τ = 0) →
      ∃ a b : Finset (Fin n → Bool) → K,
        (∀ S, a S ≠ 0 → is_hypercube_rips_section n r S ∧ v ∈ S) ∧
        (∀ s, b s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r + 1) ∧
        ∀ F : Finset (Fin n → Bool), v ∈ F → F.card = 2 ^ r →
          c F - (∑ S, a S * z S F) = simplicial_boundary b F
