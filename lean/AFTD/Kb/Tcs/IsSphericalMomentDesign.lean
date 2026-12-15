import AFTD.Prelude

/-!
# is_spherical_moment_design

Topic: combinatorics   Node: c47fa470dd00

Provenance: formalization of a published result. Source: Tirasan Khandhawit, Constant distance potentials, cross-polytopes and tight spherical 5-designs, arXiv:2612.17520, Conjecture 4.3 and Sections 1.2 and 4.4. The spherical design condition is written as rotation invariance of each directional moment, equivalently exact polynomial averages by polarization and averaging over the sphere. https://arxiv.org/pdf/2612.17520

For natural d,N,p and an indexed family u of N vectors in real Euclidean d-space, require u to be injective, all u i to have norm one, and for each integer k from 1 to p inclusive the sum over i of the kth power of the real inner product of x with u i to be the same for all unit vectors x. This predicate imposes no lower bound on d, N or p.
-/

def is_spherical_moment_design {d N : ℕ} (p : ℕ)
    (u : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  Function.Injective u ∧ (∀ i, ‖u i‖ = 1) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ p →
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ‖y‖ = 1 →
        (∑ i, (inner ℝ x (u i)) ^ k) = ∑ i, (inner ℝ y (u i)) ^ k
