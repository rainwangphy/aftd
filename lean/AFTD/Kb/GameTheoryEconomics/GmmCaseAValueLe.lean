import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GMMExecution
import AFTD.Kb.GameTheoryEconomics.GmmIsCaseA

/-!
# gmm_case_A_value_le

Topic: social_choice   Node: 242e4bbc5f3c

Provenance: helper lemma. arXiv:2612.16854 Lemma 3.2, Case (A)

If an edge (i, a) satisfies Case (A) and agent i is matched to item b in M_{k-1}, then v_i(a) ≤ v_i(b) by the greedy choice among available items.
-/

/-- Case (A) value inequality: v_i(a) ≤ v_i(M_{k-1}(i)). -/
theorem gmm_case_A_value_le {Agent Item : Type*} (E : GMMExecution Agent Item) (i : Agent) (a b : Item)
    (h_match : E.match_item i = Option.some b) (hA : gmm_is_case_A E i a) :
    E.v i a ≤ E.v i b := by
  exact E.available_le i b a h_match hA.2
