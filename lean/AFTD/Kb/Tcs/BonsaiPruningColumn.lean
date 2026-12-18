import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiFringeCount

/-!
# bonsai_pruning_column

Topic: combinatorics   Node: 337f6ceaf0d2

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Explicit polynomial for bonsai_hook_column_expansion. Experiments 66035, 66051.

For each vertex x and each set U of n−j vertices realized as the ancestor union of a sample of size at least n−k inside the subtree of x, put d equal to the size of that subtree intersected with U and m equal to the number of maximal elements of U. Sum X^(n−d) times (1+X)^(d−m−f), where f is n−j minus the total leaf count and e. Use natural subtraction throughout.
-/

noncomputable def bonsai_pruning_column {n : ℕ} (A : Fin n → Fin n → Prop)
    (k e j : ℕ) : Polynomial ℕ := by
  classical
  let hull := fun S : Finset (Fin n) => Finset.univ.filter (fun y => ∃ z ∈ S, A y z)
  let maxes := fun U : Finset (Fin n) => U.filter (fun y => ∀ z ∈ U, A y z → y = z)
  let f := n-j-bonsai_fringe_count A 1-e
  exact ∑ x, ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => n-U.card = j),
    if ∃ i ≤ k, ((Finset.univ.powersetCard (n-i)).filter
         (fun S => S ⊆ bonsai_descendants A x ∧ hull S = U)).Nonempty then
      Polynomial.X^(n-(U ∩ bonsai_descendants A x).card) *
        (Polynomial.X+1)^((U ∩ bonsai_descendants A x).card-(maxes U).card-f)
    else 0
