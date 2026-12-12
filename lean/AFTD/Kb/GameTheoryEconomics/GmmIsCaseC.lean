import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GMMExecution

/-!
# gmm_is_case_C

Topic: social_choice   Node: 56d9c1bec269

Provenance: formalization of a published result. Source: arXiv:2612.16854 Lemma 3.2, Case (C)

An edge (i, a) satisfies Case (C) of the edge classification lemma if both agent i and item a are unmatched in M_{k-1} (that is, step_agent i = ⊤ and step_item a = ⊤).
-/

/-- Case (C) of the edge classification lemma: both agent i and item a are unmatched in M_{k-1}. -/
def gmm_is_case_C {Agent Item : Type*} (E : GMMExecution Agent Item) (i : Agent) (a : Item) : Prop := E.step_agent i = ⊤ ∧ E.step_item a = ⊤
