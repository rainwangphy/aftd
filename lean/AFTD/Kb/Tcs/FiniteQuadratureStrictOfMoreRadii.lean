import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteQuadratureAbsoluteMomentExtremality

/-!
# finite_quadrature_strict_of_more_radii

Topic: online_algorithms   Node: c822b7332f1a

Provenance: helper lemma. Helper for the normal-moment and quadrature route to OP-3053.

If two finite rules on nonnegative radii match the specified squared-radius moments, the second rule is nonempty, the first rule has positive weights and injective radii, and its index type is larger, then its mean radius is strictly smaller than the second rule’s.
-/

open Finset Filter Polynomial
open scoped Topology

theorem finite_quadrature_strict_of_more_radii
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (x w : A → ℝ) (y v : B → ℝ) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hinj : Function.Injective x) (hcard : Fintype.card B < Fintype.card A)
    (mom : ∀ P : Polynomial ℝ, P.natDegree < 2 * Fintype.card B →
      (∑ i, w i * P.eval ((x i)^2)) = ∑ j, v j * P.eval ((y j)^2)) :
    (∑ i, w i * x i) < ∑ j, v j * y j := by
  classical
  have fresh : ∃ i, 0 < w i ∧ ∀ j, x i ≠ y j := by
    by_contra h
    have all : ∀ i, ∃ j, x i = y j := by
      intro i
      by_contra hi
      apply h
      refine ⟨i, hw i, ?_⟩
      intro j eq
      exact hi ⟨j, eq⟩
    let f : A → B := fun i => Classical.choose (all i)
    have hf (i : A) : x i = y (f i) := Classical.choose_spec (all i)
    have fi : Function.Injective f := by
      intro a b hab
      apply hinj
      exact (hf a).trans ((congrArg y hab).trans (hf b).symm)
    exact (not_le_of_gt hcard) (Fintype.card_le_of_injective f fi)
  exact (finite_quadrature_absolute_moment_extremality x w y v
    (fun i => (hw i).le) hx hy mom).2 fresh
