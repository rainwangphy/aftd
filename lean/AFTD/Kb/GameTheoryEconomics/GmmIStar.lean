import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GmmTopItem
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# gmm_i_star

Topic: social_choice   Node: 1a35a4244c2a

Provenance: helper lemma. step towards gmm_deterministic_query_distortion

For n with Fin n nonempty, a valuation profile v and preference orders succ, gmm_i_star n v succ is the first agent whose value for her top item equals the maximum of these values.
-/

/-- The first (in the `Fin n` index order) agent whose top-item value attains the maximum (the internal `i_star` of `gmm_matching`). -/
noncomputable def gmm_i_star (n : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) : Fin n := Classical.epsilon (fun i : Fin n =>
    (∀ j : Fin n, v j (gmm_top_item n (succ j)) ≤ v i (gmm_top_item n (succ i))) ∧
    (∀ j : Fin n, j < i → v j (gmm_top_item n (succ j)) < v i (gmm_top_item n (succ i))))
