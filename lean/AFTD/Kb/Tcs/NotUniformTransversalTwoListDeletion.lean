import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalTwoListDeletionCounterexample
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# not_uniform_transversal_two_list_deletion

Topic: combinatorics   Node: 9647928a3b0e

Provenance: helper lemma. Negation of the two-list deletion candidate toward arXiv:2612.00371, Conjecture 8.2.

It is false that every finite uniform family admits a deficit-scaled deletion of at most two lists as stated in the candidate.
-/

theorem not_uniform_transversal_two_list_deletion :
    ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] (s : ℕ), 0 < s →
      ∀ F : Finset (Finset V), F.Nonempty → (∀ E ∈ F, E.card = s) →
      ∃ B : Finset (Finset V), B ⊆ F ∧ B.Nonempty ∧ B.card ≤ 2 ∧
        ((F \ B).card - finset_transversal_number (F \ B)) ≤ (F.card - finset_transversal_number F) ∧
        (1 - Real.exp (-1)) ^ ((F.card - finset_transversal_number F) -
          ((F \ B).card - finset_transversal_number (F \ B))) *
          uniform_minimal_transversal_weight s (F \ B) ≤ uniform_minimal_transversal_weight s F) := by
  intro h
  obtain ⟨F,hF,hu,hfail⟩ := uniform_transversal_two_list_deletion_counterexample
  exact hfail (h 18 (by decide) F hF hu)
