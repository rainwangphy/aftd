import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PluralityDictatorshipMech
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# plurality_consensus_outcome_of_ge_three

Topic: social_choice   Node: 65301128a1e1

Provenance: helper lemma. arXiv:2612.38211 Theorem 3.4

For n ≥ 3 voters and m > 0 candidates, the Plurality+Dictatorship mechanism on the consensus strategy profile where every voter reports candidate c* outputs c*.
-/

/-- Consensus profile outcome for Plurality+Dictatorship when n >= 3. -/
lemma plurality_consensus_outcome_of_ge_three {S : Type*} [MetricSpace S]
    {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m) (c_star : Fin m) :
    plurality_dictatorship_mech n m hm (fun _ => c_star) = c_star := by
  have h_score : ∀ c : Fin m,
      (Finset.univ.filter (fun (i : Fin n) => (c_star : Fin m) = c)).card =
        if c = c_star then n else 0 := by
    intro c
    split_ifs with h
    · subst h
      simp
    · have : (Finset.univ.filter (fun (i : Fin n) => (c_star : Fin m) = c)) = ∅ := by
        ext i
        simp [Ne.symm h]
      simp [this]
  unfold plurality_dictatorship_mech
  rw [if_pos hn]
  dsimp
  generalize_proofs pf_ne hbest
  rw [Finset.min'_eq_iff]
  have h_score_star : (Finset.univ.filter (fun (i : Fin n) => (c_star : Fin m) = c_star)).card = n := by
    rw [h_score, if_pos rfl]
  have h_max : (Finset.image (fun c => (Finset.univ.filter (fun (i : Fin n) => (c_star : Fin m) = c)).card) Finset.univ).max' pf_ne = n := by
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
      rw [h_score]
      split_ifs <;> omega
    · have : n ∈ Finset.image (fun c => (Finset.univ.filter (fun (i : Fin n) => (c_star : Fin m) = c)).card) Finset.univ := by
        rw [Finset.mem_image]
        exact ⟨c_star, Finset.mem_univ _, h_score_star⟩
      exact Finset.le_max' _ n this
  constructor
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [h_score_star, h_max]
  · intro b hb
    rw [Finset.mem_filter] at hb
    have hb_score := hb.2
    rw [h_max, h_score] at hb_score
    split_ifs at hb_score with heq
    · rw [heq]
    · omega
