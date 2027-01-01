import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrTwoStepSizeMapIff
import AFTD.Kb.GameTheoryEconomics.EjrSizeMapIff
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_three_step_size_map_iff

Topic: social_choice   Node: 097ae17b2108

Provenance: helper lemma. OP-22, IN-3737. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare the single-size theorem in arXiv:1407.8269 Theorem 10, the fixed-size reconfiguration problem in arXiv:2504.15157 and the open ranking question in arXiv:2612.35194. Experiments 98103 and 98105, tool ejr_size_frontier. See state/campaigns/ejr_committee_monotone_chain_exists/maps.md.

For a profile A of approval ballots on m candidates, a size map assigns to each committee W a natural target t(W) at most m, monotonically under inclusion. A fixed EJR committee has exactly t(W) members and satisfies EJR at that size. Allow any natural number of voters. Every size map whose increase on inserting one candidate is at most three has a fixed EJR committee if and only if there is a permutation of the candidates whose prefix of every size from zero through m satisfies EJR.
-/

theorem ejr_three_step_size_map_iff {n m : ℕ} (A : Fin n → Finset (Fin m)) :
    EJRSizeMap.test A 3 ↔
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c : ℕ) < k) := by
  rw [ejr_size_map_iff]
  constructor
  · intro h t ht cap
    let u (W : Finset (Fin m)) := min (W.card + 1) (max (W.card - 1) (t W))
    have mono : Monotone u := by
      intro W V sub
      have le := Finset.card_le_card sub
      exact min_le_min (by omega) (max_le_max (by omega) (ht sub))
    have bd (W : Finset (Fin m)) : u W ≤ m := by
      have le : W.card ≤ m := by simpa using Finset.card_le_univ W
      have hi := cap W
      unfold u
      omega
    have steps (W : Finset (Fin m)) (c : Fin m) : u (insert c W) ≤ u W + 3 := by
      have le := Finset.card_insert_le c W
      unfold u
      omega
    obtain ⟨W,ok⟩ := h u mono bd steps
    have eq := ok.1
    unfold u at eq
    have fix : t W = u W := by unfold u; omega
    exact ⟨W,by rwa [fix]⟩
  · exact fun h t ht cap _ => h t ht cap
