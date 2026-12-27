import AFTD.Prelude

/-!
# is_intersection_pattern

Topic: combinatorics   Node: 5950e649463f

Provenance: formalization of a published result. Source: arXiv:2612.40891, Section 1

A finite set of binary vectors B : Finset (Fin n → Fin 2) is an intersection pattern if B is non-empty and there exist a non-zero normal vector a : Fin n → ℝ (with a ≠ 0) and an offset b : ℝ such that for all binary vectors x : Fin n → Fin 2, the linear combination ∑ i : Fin n, a i * (x i : ℝ) equals b if and only if x ∈ B.
-/

/-- A non-empty set of binary vectors B in {0,1}^n is an intersection pattern if it is cut out by an affine hyperplane in ℝ^n. -/
def is_intersection_pattern {n : ℕ} (B : Finset (Fin n → Fin 2)) : Prop := B.Nonempty ∧ ∃ (a : Fin n → ℝ) (b : ℝ), a ≠ 0 ∧
    ∀ x : Fin n → Fin 2, (∑ i : Fin n, a i * (x i : ℝ) = b) ↔ x ∈ B
