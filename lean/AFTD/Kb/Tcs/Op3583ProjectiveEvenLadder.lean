import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_projective_even_ladder

Topic: combinatorics   Node: ebcd9fccb267

Provenance: helper lemma. step towards antipodal_distance_potential_projective_rigidity

A projective (even) angular ladder in dimension d at order q: a sequence K of real functions of one variable together with coefficients c, such that K 0 is a polynomial in 1−u² of degree at most q with value D at u=1; each step k<q applies K(k+1) z = (2(q−k))(2(q−k)+d−2)·K k z − A(K k) for every angular action A at z (the eigenvalue is that of degree 2(q−k)); every K k is nonnegative on [−1,1]; and K q 1 is the product of the shifted positive eigenvalues. The square (in u) is what replaces the odd degrees, since the antipodal doubled potential carries only even harmonics.
-/

/-- Even-degree (projective) angular ladder: a degree-q chain in powers of 1−u² with the even harmonic eigenvalues 2(q−k)(2(q−k)+d−2). -/
def op3583_projective_even_ladder (d : ℝ) (q D : ℕ) : Prop := ∃ (K : ℕ → ℝ → ℝ) (c : ℕ → ℝ),
    (∀ u : ℝ, K 0 u = ∑ j ∈ Finset.range (q+1), c j * (1 - u^2)^j) ∧
    K 0 1 = (D : ℝ) ∧
    (∀ k < q, ∀ z : ℝ, ∀ A : (ℝ → ℝ) →ₗ[ℝ] ℝ, op3583_angular_action d z A →
      K (k+1) z = (2*((q:ℝ)-(k:ℝ)))*(2*((q:ℝ)-(k:ℝ))+d-2)*K k z - A (K k)) ∧
    (∀ k ≤ q, ∀ z : ℝ, |z| ≤ 1 → 0 ≤ K k z) ∧
    K q 1 = ∏ k ∈ Finset.range q, (2*((q:ℝ)-(k:ℝ)))*(2*((q:ℝ)-(k:ℝ))+d-2)
