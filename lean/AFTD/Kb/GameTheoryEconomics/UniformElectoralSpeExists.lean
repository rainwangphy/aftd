import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformElectoralSpe
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff
import AFTD.Kb.GameTheoryEconomics.UniformElectoralShare
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlayLength

/-!
# uniform_electoral_spe_exists

Topic: equilibria   Node: 87e095ddcab5

Provenance: formalization of a published result. Source: arXiv:2612.23214, Proposition 1 for the uniform distribution on [0,1]. Includes the empty game and gives the backward induction proof.

For every natural number n there exists a pure strategy profile σ of type List (Option ℝ) → Option ℝ such that is_uniform_electoral_spe n σ holds. This is existence of some subgame perfect equilibrium for the uniform electorate, with no claim about its outcome.
-/

theorem uniform_electoral_spe_exists (n : ℕ) :
    ∃ σ : List (Option ℝ) → Option ℝ, is_uniform_electoral_spe n σ := by
  classical
  let u (σ : List (Option ℝ) → Option ℝ) (h : List (Option ℝ)) (a : Option ℝ) :=
    uniform_electoral_payoff a (sequential_electoral_play σ (n - (h.length + 1)) (h ++ [a]))
  have best (σ : List (Option ℝ) → Option ℝ) (h : List (Option ℝ)) :
      ∃ a, is_valid_candidate_action a ∧
        ∀ b, is_valid_candidate_action b → u σ h b ≤ u σ h a := by
    let S := u σ h '' {a | is_valid_candidate_action a}
    have fin : S.Finite := by
      let N := h.length + 1 + (n - (h.length + 1))
      have ub : S ⊆ insert (0:ℝ) (insert (-1:ℝ)
          ((fun i : ℕ => 1 / (i:ℝ)) '' Set.Iic N)) := by
        rintro _ ⟨a, _, rfl⟩
        cases a with
        | none => exact Set.mem_insert _ _
        | some x =>
          let xs := (sequential_electoral_play σ (n - (h.length + 1))
            (h ++ [some x])).filterMap id
          let v := uniform_electoral_share xs
          change (if xs.all (fun y => decide (v y ≤ v x)) then
            1 / ((xs.map v).count (v x) : ℝ) else -1) ∈ _
          split
          · right; right
            refine ⟨(xs.map v).count (v x), ?_, rfl⟩
            apply le_trans List.count_le_length
            rw [List.length_map]
            apply le_trans (List.length_filterMap_le _ _)
            simp [sequential_electoral_play_length, N]
          · exact Or.inr (Or.inl rfl)
      exact ((((Set.finite_Iic N).image (fun i : ℕ => 1 / (i:ℝ))).insert _).insert _).subset ub
    obtain ⟨_, ⟨a, va, rfl⟩, ma⟩ := Set.exists_max_image S id fin
      ⟨u σ h none, none, (show is_valid_candidate_action none from trivial), rfl⟩
    exact ⟨a, va, fun b vb => ma _ ⟨b, vb, rfl⟩⟩
  have construction (k : ℕ) :
      ∃ σ : List (Option ℝ) → Option ℝ, ∀ h : List (Option ℝ),
        h.length < n → n - h.length ≤ k →
        is_valid_candidate_action (σ h) ∧
        ∀ a, is_valid_candidate_action a → u σ h a ≤ u σ h (σ h) := by
    induction k with
    | zero => exact ⟨fun _ => none, fun h lt le => False.elim (by omega)⟩
    | succ k ih =>
      obtain ⟨σ, hσ⟩ := ih
      choose f hf using best σ
      let τ (h : List (Option ℝ)) := if n - h.length = k + 1 then f h else σ h
      have stable (m : ℕ) (t : List (Option ℝ)) (ht : n - t.length ≤ k) :
          sequential_electoral_play τ m t = sequential_electoral_play σ m t := by
        induction m generalizing t with
        | zero => rfl
        | succ m ih =>
          change sequential_electoral_play τ m (t ++ [τ t]) =
            sequential_electoral_play σ m (t ++ [σ t])
          rw [show τ t = σ t from if_neg (by omega)]
          apply ih
          simp only [List.length_append, List.length_singleton]
          omega
      refine ⟨τ, ?_⟩
      intro h lt le
      have eq (a : Option ℝ) : u τ h a = u σ h a := by
        unfold u
        rw [stable _ _ (by simp only [List.length_append, List.length_singleton]; omega)]
      simp only [eq]
      by_cases test : n - h.length = k + 1
      · rw [show τ h = f h from if_pos test]
        exact hf h
      · rw [show τ h = σ h from if_neg test]
        exact hσ h lt (by omega)
  obtain ⟨σ, hσ⟩ := construction n
  exact ⟨σ, fun h hl _ => hσ h hl (Nat.sub_le _ _)⟩
