import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarBoxEulerFactorTriples
import AFTD.Kb.NumberTheory.DavenportDet

/-!
# planar_box_merged_atom

Topic: elementary_number_theory   Node: c02a694ce06c

Provenance: helper lemma. step towards planar_box_near_extremal_zero_sum_orbits_euler_product

The corner-triangle merger multiset: with A = (m,m), B = (-m, m-a), C = (m-b, -m), it holds det(B,C) - Σ k(u,v,w)·u copies of A, det(C,A) - Σ k·v copies of B, det(A,B) - Σ k·w copies of C, plus for every factor triple c with multiplicity k c one copy of uA+vB+wC.
-/

/-- The corner-triangle merged atom built from a merger function k over the factor triples of (m,a,b). -/
noncomputable def planar_box_merged_atom (m a b : ℕ) (k : ℕ × ℕ × ℕ → ℕ) : Multiset (ℤ × ℤ) := by
  let A : ℤ × ℤ := ((m : ℤ), (m : ℤ))
  let B : ℤ × ℤ := (-(m : ℤ), (m : ℤ) - (a : ℤ))
  let C : ℤ × ℤ := ((m : ℤ) - (b : ℤ), -(m : ℤ))
  let T := planar_box_euler_factor_triples m a b
  let P : ℕ × ℕ × ℕ → ℤ × ℤ := fun c =>
    ((c.1 : ℤ) * A.1 + (c.2.1 : ℤ) * B.1 + (c.2.2 : ℤ) * C.1,
     (c.1 : ℤ) * A.2 + (c.2.1 : ℤ) * B.2 + (c.2.2 : ℤ) * C.2)
  let su : ℤ := ∑ c ∈ T, (k c : ℤ) * (c.1 : ℤ)
  let sv : ℤ := ∑ c ∈ T, (k c : ℤ) * (c.2.1 : ℤ)
  let sw : ℤ := ∑ c ∈ T, (k c : ℤ) * (c.2.2 : ℤ)
  exact Multiset.replicate (davenport_det B C - su).toNat A +
    Multiset.replicate (davenport_det C A - sv).toNat B +
    Multiset.replicate (davenport_det A B - sw).toNat C +
    ∑ c ∈ T, Multiset.replicate (k c) (P c)
