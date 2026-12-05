import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.NotUniformTransversalTwoListDeletion

/-!
# not_uniform_transversal_two_list_deletion_2

Topic: combinatorics   Node: 765e88e8d6d0

Provenance: original. Related work: refutes `uniform_transversal_two_list_deletion`

The statement `uniform_transversal_two_list_deletion` is false: The verified seven-list eighteen-uniform family fails every one- and two-list deletion comparison.
-/

theorem not_uniform_transversal_two_list_deletion_2 : ¬ (∀ {V : Type} [Fintype V] [DecidableEq V]
    (s : ℕ) (hs : 0<s) (F : Finset (Finset V)) (hne : F.Nonempty)
    (hu : ∀ E∈F, E.card=s), ∃ B : Finset (Finset V), B⊆F ∧ B.Nonempty ∧ B.card≤2 ∧
      ((F\B).card-finset_transversal_number (F\B)) ≤ (F.card-finset_transversal_number F) ∧
      (1-Real.exp (-1)) ^ ((F.card-finset_transversal_number F)-
        ((F\B).card-finset_transversal_number (F\B))) *
        uniform_minimal_transversal_weight s (F\B) ≤ uniform_minimal_transversal_weight s F) := by exact not_uniform_transversal_two_list_deletion
