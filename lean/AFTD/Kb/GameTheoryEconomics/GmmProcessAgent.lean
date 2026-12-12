import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# gmm_process_agent

Topic: social_choice   Node: 1a580cde8b4a

Provenance: helper lemma. step towards gmm_deterministic_query_distortion

At threshold tau, agent i is skipped if already matched in the partial matching M; otherwise a is her most preferred item not used by M and (i,a) is added when v i a ≥ tau.
-/

/-- Single agent step of Mechanism 3.1 at threshold `τ` (the internal `processAgent` of `gmm_matching`). -/
noncomputable def gmm_process_agent (n : ℕ) [Nonempty (Fin n)] (v : Fin n → Fin n → NNReal) (succ : Fin n → LinearOrder (Fin n)) (τ : NNReal) (M : List (Fin n × Fin n)) (i : Fin n) : List (Fin n × Fin n) := if i ∈ (M.map Prod.fst).toFinset then M
  else
    let avail := Finset.univ \ (M.map Prod.snd).toFinset
    if h : avail.Nonempty then
      let a := @Finset.max' (Fin n) (succ i) avail h
      if v i a ≥ τ then (i, a) :: M else M
    else M
