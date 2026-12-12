import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GMMExecution

/-!
# gmm_is_case_A

Topic: social_choice   Node: dc0ade87ae9d

Provenance: formalization of a published result. Source: arXiv:2612.16854 Lemma 3.2, Case (A)

An edge (i, a) satisfies Case (A) of the edge classification lemma if agent i is matched in M_{k-1} and item a was available just before i was matched (that is, step_agent i ≠ ⊤ and step_agent i ≤ step_item a).
-/

/-- Case (A) of the edge classification lemma: agent i is matched in M_{k-1} and item a was available just before i was matched. -/
def gmm_is_case_A {Agent Item : Type*} (E : GMMExecution Agent Item) (i : Agent) (a : Item) : Prop := E.step_agent i ≠ ⊤ ∧ E.step_agent i ≤ E.step_item a
