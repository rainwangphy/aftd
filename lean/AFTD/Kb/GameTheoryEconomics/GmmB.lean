import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GmmTopItem

/-!
# gmm_B

Topic: social_choice   Node: 11fd03bbf378

Provenance: helper lemma. step towards gmm_deterministic_query_distortion

For n with Fin n nonempty, a valuation profile v and preference orders succ, gmm_B n v succ is the maximum over agents i of v i (top item of i), i.e. the largest value any agent has for her favourite item.
-/

/-- The value B of the initial edge: the largest top-item value over all agents (the internal `B` of `gmm_matching`). -/
noncomputable def gmm_B (n : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) : NNReal := Finset.univ.sup' Finset.univ_nonempty (fun i => v i (gmm_top_item n (succ i)))
