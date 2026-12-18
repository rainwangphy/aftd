import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformElectoralSpe
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff
import AFTD.Kb.GameTheoryEconomics.UniformElectoralShare
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveForcedMedianContinuation
import AFTD.Kb.GameTheoryEconomics.UniformElectoralSpeExists
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveOppositeReply
import AFTD.Kb.GameTheoryEconomics.UniformElectoralFiveOppositeReplyDeterrence
import AFTD.Kb.Tcs.G

/-!
# uniform_electoral_five_median_exists

Topic: equilibria   Node: 06c2e1496bd3

Provenance: original. Related work: OP-3782. Uniform version of the election in arXiv:2612.23214, Section 2 and Section 4.5, Remark 3. Its nonuniform five-player example excludes this outcome. It leaves the uniform question open. This is part of an existence proof for the median outcome. Exact checks of candidate replies in experiments 66994 and 66995 motivated the proof.

There exists a pure profile σ in the five-player sequential election with a uniform electorate on [0,1] which is subgame perfect and whose outcome from the empty history is entry at 1/2, three abstentions, and entry at 1/2.
-/

namespace UEl
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
lemma first_bound {σ : List (Option ℝ) → Option ℝ}
    (hs : is_uniform_electoral_spe 5 σ) (a : Option ℝ) (va : is_valid_candidate_action a) :
    uniform_electoral_payoff a (sequential_electoral_play σ 4 [a]) ≤ 1/2 := by
  cases a with
  | none => norm_num [uniform_electoral_payoff]
  | some x =>
    obtain ⟨ys,e,r⟩ := play_rest hs 4 [some x] (by simpa [valid] using va) rfl
    rw [payoff_eq,e]
    change value (x::ys) x ≤ 1/2
    cases ys with
    | nil =>
      rcases r.last (by decide) with ⟨_,w⟩|⟨ps,v,w,_⟩
      · have t : value [x,x] x ≤ 0 := w x va
        norm_num [value] at t
      · simp at w
    | cons y zs =>
      have g : win (x::y::zs) y := r.wins y (by simp)
      by_contra! l
      have h := val_win (show 0 ≤ value (x::y::zs) x by linarith)
      have q := le_antisymm (h y (by simp)) (g x (by simp))
      rw [val_of_win h] at l
      simp only [List.map_cons,q,List.count_cons_self] at l
      have b : (2:ℝ) ≤ ↑(((zs.map (sh (x::y::zs))).count (sh (x::y::zs) x))+1+1) := by
        norm_cast
        omega
      exact (not_lt.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) b)) l

lemma median_exists :
    ∃ σ : List (Option ℝ) → Option ℝ, is_uniform_electoral_spe 5 σ ∧
      sequential_electoral_play σ 5 [] = [some m,none,none,none,some m] := by
  obtain ⟨σ,hs⟩ := uniform_electoral_spe_exists 5
  let τ := fun h : List (Option ℝ) => if h = [] then some m else σ h
  have same (h : List (Option ℝ)) (ne : h ≠ []) : τ h = σ h := if_neg ne
  have rest (k : ℕ) (h : List (Option ℝ)) (ne : h ≠ []) :
      sequential_electoral_play τ k h = sequential_electoral_play σ k h := by
    induction k generalizing h with
    | zero => rfl
    | succ k ih =>
      change sequential_electoral_play τ k (h ++ [τ h]) =
        sequential_electoral_play σ k (h ++ [σ h])
      rw [same h ne,ih _ (by simp)]
  have root : τ [] = some m := if_pos rfl
  refine ⟨τ,?_,?_⟩
  · intro h len hv
    by_cases he : h = []
    · subst h
      rw [root]
      refine ⟨⟨ml,mr⟩,?_⟩
      intro a ha
      change uniform_electoral_payoff a (sequential_electoral_play τ 4 [a]) ≤
        uniform_electoral_payoff (some m) (sequential_electoral_play τ 4 [some m])
      rw [rest _ _ (by simp),rest 4 [some m] (by simp),show sequential_electoral_play σ 4 [some m] = [some m,none,none,none,some m] from uniform_electoral_five_forced_median_continuation hs]
      apply (first_bound hs a ha).trans
      norm_num [uniform_electoral_payoff,List.filterMap_cons]
    · rw [same h he]
      refine ⟨(hs h len hv).1,fun a ha => ?_⟩
      rw [rest _ (h ++ [a]) (by simp),rest _ (h ++ [σ h]) (by simp)]
      exact (hs h len hv).2 a ha
  · change sequential_electoral_play τ 4 [τ []] = _
    rw [root,rest _ _ (by simp),show sequential_electoral_play σ 4 [some m] = [some m,none,none,none,some m] from uniform_electoral_five_forced_median_continuation hs]

end
end UEl

theorem uniform_electoral_five_median_exists :
    ∃ σ : List (Option ℝ) → Option ℝ, is_uniform_electoral_spe 5 σ ∧
      sequential_electoral_play σ 5 [] = [some (1/2), none, none, none, some (1/2)] := UEl.median_exists
