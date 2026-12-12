import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GMMExecution
import AFTD.Kb.GameTheoryEconomics.GmmIsCaseC

/-!
# not_gmm_case_C_value_lt

Topic: social_choice   Node: c698b7c74cd3

Provenance: original. Related work: refutes `gmm_case_C_value_lt`

The statement `gmm_case_C_value_lt` is false: The GMMExecution structure contains no relation between `step_agent i = ⊤` (unmatched agent) and `level_agent i`. In particular `level_item` defaults to ⊤ when an item is unmatched, but `level_agent` is an unconstrained field with only `level_i_star : level_agent i_star = 0` and `level_mono : level_agent i < level_agent j → step_agent i < step_agent j`. Since `step_agent i = ⊤` makes the conclusion of `level_mono` always false, `level_mono` imposes no lower bound on `level_agent i`. Hence the threshold invariant E.threshold_inv, which needs `↑(k-1) < level_agent i` and `↑(k-1) < level_item a`, cannot be applied. A concrete counterexample: Agent = Item = PUnit, k = 2, v ≡ 0, B = 0, r = 1, tau ≡ 0, match_item/match_agent constantly `some unit`, step_agent/step_item constantly ⊤, level_agent constantly 0, level_item constantly ⊤. Every field holds (level_mono's hypothesis is `0 < 0`, and level_match_ge/threshold_inv hypotheses are vacuous), gmm_is_case_C E unit unit holds, yet the conclusion is `0 < 0`.
-/

theorem not_gmm_case_C_value_lt : ¬ (∀ {Agent Item : Type*} (E : GMMExecution Agent Item) (i : Agent) (a : Item)
    (hC : gmm_is_case_C E i a), E.v i a < E.tau (E.k - 1)) := by
  intro h
  have key := @h PUnit PUnit
    (GMMExecution.mk (fun _ _ => 0) 2 (by norm_num) 1 (le_refl 1) 0
      (fun _ _ => le_refl 0) (fun _ => 0) (fun ℓ _ => by norm_num) (by norm_num)
      PUnit.unit PUnit.unit rfl (fun _ => some PUnit.unit) (fun _ => some PUnit.unit)
      (fun i a => by
        constructor <;> intro _
        · rw [Subsingleton.elim i PUnit.unit]
        · rw [Subsingleton.elim a PUnit.unit]) rfl
      (fun _ => ⊤) (fun _ => 0) (fun _ => ⊤) (fun _ => ⊤) rfl
      (fun i j h => by simp at h)
      (fun j a ℓ _ hl h1 h2 => le_refl 0)
      (fun i b a _ _ => le_refl 0)
      (fun ℓ i a h1 h2 hl1 hl2 => by simp at hl1))
    PUnit.unit PUnit.unit ⟨rfl, rfl⟩
  simp at key
