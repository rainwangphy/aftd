import AFTD.Prelude

/-!
# triorthogonal_pivot_chain

Topic: information   Node: e0c170cbf352

Provenance: helper lemma. arXiv:2612.41005, Theorem 1 helper, Section IV, Step 1. Membership of the difference of two labels in a span expresses equality in the quotient.

Auxiliary predicate for Proposition 3. The t chosen check columns are independent. Write V j for the span of the pivot columns with index below j, with indices starting at zero. T j indicates the class of the j-th pivot modulo V j. Each such class has odd intersection with some binary common-kernel vector that is even on all earlier classes.
-/

noncomputable def triorthogonal_pivot_chain
    {h k n : ℕ} (B : Matrix (Fin h) (Fin n) (ZMod 2))
    (L : Matrix (Fin k) (Fin n) (ZMod 2))
    {t : ℕ} (s : Fin t → Fin n) (T : Fin t → Fin n → ZMod 2) :
    Prop := by
  classical
  let a := fun i : Fin n => fun r : Fin h => B r i
  let V := fun j : ℕ => Submodule.span (ZMod 2)
    {u | ∃ l : Fin t, l.val < j ∧ u = a (s l)}
  exact LinearIndependent (ZMod 2) (fun j => a (s j)) ∧
    (∀ j i, T j i = if a i - a (s j) ∈ V j.val then 1 else 0) ∧
    ∀ j, ∃ y : Fin n → ZMod 2, B.mulVec y = 0 ∧ L.mulVec y = 0 ∧
      (∑ i : Fin n, T j i * y i) = 1 ∧
      ∀ l : Fin t, l < j → (∑ i : Fin n, T l i * y i) = 0
