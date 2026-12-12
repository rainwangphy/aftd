import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GMMExecution

/-!
# gmm_is_case_B

Topic: social_choice   Node: 13e8b879515b

Provenance: formalization of a published result. Source: arXiv:2612.16854 Lemma 3.2, Case (B)

Given types Agent and Item, an execution E : GMMExecution Agent Item, an agent i : Agent, and an item a : Item, gmm_is_case_B E i a asserts that E.step_item a ≠ ⊤ and E.step_item a < E.step_agent i.
-/

/-- Case (B) of the edge classification lemma: item a is matched in M_{k-1} to j ≠ i, and either i is unmatched or a was matched before i. -/
def gmm_is_case_B {Agent Item : Type*} (E : GMMExecution Agent Item) (i : Agent) (a : Item) : Prop := E.step_item a ≠ ⊤ ∧ E.step_item a < E.step_agent i
