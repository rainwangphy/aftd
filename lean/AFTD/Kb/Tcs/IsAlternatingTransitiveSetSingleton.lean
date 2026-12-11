import AFTD.Prelude
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# is_alternating_transitive_set_singleton

Topic: combinatorics   Node: 19ec117f6351

Provenance: helper lemma. arXiv:2612.14000 Sec. 1.4, A parity identity for tournaments and the inducibility of carousels

Every singleton vertex set in a 2-coloured tournament is an alternating transitive 1-set.
-/

/-- Every singleton set is an alternating transitive 1-set. -/
theorem is_alternating_transitive_set_singleton {V : Type*} [DecidableEq V]
    (T : Digraph V) (c : V → Bool) (v : V) :
    is_alternating_transitive_set T c 1 {v} := by
  refine ⟨Finset.card_singleton v, (fun _ => v), fun x y _ => Subsingleton.elim x y, ?_, ?_, ?_⟩
  · ext x
    simp
  · intro i j hij
    cases Subsingleton.elim i j
    exact False.elim (lt_irrefl i hij)
  · intro i h
    omega
