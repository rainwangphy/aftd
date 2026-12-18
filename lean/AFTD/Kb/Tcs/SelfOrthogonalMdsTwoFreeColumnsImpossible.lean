import AFTD.Prelude
import AFTD.Kb.Tcs.MdsArcColumnCompletion
import AFTD.Kb.Tcs.SelfOrthogonalMdsPuncturedEvaluationImpossible
import AFTD.Kb.Tcs.IsSelfOrthogonalMdsCode
import AFTD.Kb.Tcs.IsMdsCode

/-!
# self_orthogonal_mds_two_free_columns_impossible

Topic: information   Node: 939e2ec295ab

Provenance: original. Related work: arXiv:2611.30048 Conjecture 2 (OP-2246)

Let F be a finite field with decidable equality and cardinality q = 2d + 3 for a natural number d at least 2. Let C be a subspace of functions from Fin (q+1) to F. Label the coordinates by a bijection e from Option F to Fin (q+1). Suppose v is a function from F to F, nonzero at every nonzero x. Let w be a sequence of vectors indexed by the natural numbers. For each i ≤ d and nonzero x in F suppose w(i) at e(some x) equals v(x) times x^i. Both e(some 0) and e(none) are unrestricted. If C equals the span over F of the w(i) with i ≤ d, then C is not a self-orthogonal MDS code of length q+1 and dimension d+1.
-/

theorem self_orthogonal_mds_two_free_columns_impossible
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 2 ≤ d) (hq : Fintype.card F = 2*d+3)
    (C : Subspace F (Fin (Fintype.card F + 1) → F))
    (e : Option F ≃ Fin (Fintype.card F + 1))
    (v : F → F) (hv : ∀ x, x ≠ 0 → v x ≠ 0)
    (w : ℕ → Fin (Fintype.card F + 1) → F)
    (hw : ∀ i ≤ d, ∀ x : F, x ≠ 0 → w i (e (some x)) = v x * x^i)
    (hspan : Submodule.span F (w '' Set.Iic d) = C) :
    ¬ is_self_orthogonal_mds_code (Fintype.card F + 1) (d+1) C := by
  intro hc
  obtain ⟨e',v',hv',hw'⟩ := mds_arc_column_completion hd hq C e v hv w hw hspan hc.2
  exact self_orthogonal_mds_punctured_evaluation_impossible (by omega) hq C e' v' hv' w hw' hspan hc
