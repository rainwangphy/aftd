import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# distance_radial_zonal_certificate

Topic: combinatorics   Node: 5d2f39c40f47

Provenance: helper lemma. OP-4040. IN-2547. Proposed general replacement for a common companion polynomial, retaining the diagonal on the actual radii. Experiments 70870, 70919, 73075 and 73090.

A radial zonal certificate with level D for the specified radii. At degrees one through m the coefficient matrix is nonpositive as a quadratic form, restricted at k at most p to vectors perpendicular to the radial weights of degree k. The diagonal angular evaluation including the constant is at least D. For each pair of distinct indices and angular argument in the unit interval from minus one to one, the arithmetic mean of the squared p-th radial powers plus the product of the p-th powers times the nonconstant angular sum is nonnegative, with equality allowed only for equal radii.
-/

def distance_radial_zonal_certificate {N : ℕ} (d p m : ℕ) (r : Fin N → ℝ)
    (K : ℕ → Fin N → Fin N → ℝ) (D : ℝ) : Prop := 
  (∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ u : Fin N → ℝ,
    (k ≤ p → (∑ i, u i * op3583_radial_term d p (p-k) ((r i+(r i)⁻¹)/2)) = 0) →
    (∑ i, ∑ j, u i*u j*K k i j) ≤ 0) ∧
  (∀ i, D ≤ 1 + ∑ k ∈ Finset.Icc 1 m, K k i i * spherical_zonal_term d k 1) ∧
  (∀ i j : Fin N, i ≠ j → ∀ z : ℝ, |z| ≤ 1 →
    let B := (((r i)^p)^2 + ((r j)^p)^2)/2 + (r i)^p * (r j)^p *
      (∑ k ∈ Finset.Icc 1 m, K k i j * spherical_zonal_term d k z)
    0 ≤ B ∧ (B = 0 → r i = r j))
