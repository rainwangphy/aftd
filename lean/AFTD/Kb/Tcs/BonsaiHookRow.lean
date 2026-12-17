import AFTD.Prelude

/-!
# bonsai_hook_row

Topic: combinatorics   Node: 75dc00a43ed0

Provenance: helper lemma. OP-3598, before dividing by union sizes in the hook formula. Experiments 65742 and 65764.

On any finite type V with a Fintype structure, for any binary relation A on V and any natural number m, sum the following integer polynomial over all m-element subsets S of V. The coefficient, as a constant polynomial, is the cardinality of the set of all x in V such that A x y holds for every y in S. Multiply this by X raised to the number of x in V for which A x y fails for every y in S.
-/

noncomputable def bonsai_hook_row {V : Type} [Fintype V] (A : V → V → Prop) (m : ℕ) :
    Polynomial ℤ := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset V).powersetCard m,
    Polynomial.C (((Finset.univ.filter (fun x => ∀ y ∈ s, A x y)).card):ℤ) *
      Polynomial.X ^ (Finset.univ.filter (fun x => ∀ y ∈ s, ¬ A x y)).card
