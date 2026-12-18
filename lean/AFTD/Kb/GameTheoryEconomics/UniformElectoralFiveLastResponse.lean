import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformElectoralSpe
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff
import AFTD.Kb.GameTheoryEconomics.UniformElectoralShare

/-!
# uniform_electoral_five_last_response

Topic: equilibria   Node: 4193e44106fd

Provenance: helper lemma. Helper for OP-3782, arXiv:2612.23214, Section 2 and Remark 3. The uniform game uses the exact midpoint formula and observes every earlier action.

Every five-player uniform electoral subgame perfect equilibrium prescribes entry at one half after the history consisting of one entry at one half and three decisions to stay out.
-/

theorem uniform_electoral_five_last_response {σ : List (Option ℝ) → Option ℝ}
    (hs : is_uniform_electoral_spe 5 σ) :
    σ [some (1/2), none, none, none] = some (1/2) := by
  have h := hs [some (1/2), none, none, none] (by decide)
    (by simp [is_valid_candidate_action]; norm_num)
  have e := h.2 (some (1/2)) (by norm_num [is_valid_candidate_action])
  have v := h.1
  generalize σ [some (1/2), none, none, none] = a at e v ⊢
  change uniform_electoral_payoff (some (1/2)) [some (1/2), none, none, none, some (1/2)] ≤
    uniform_electoral_payoff a [some (1/2), none, none, none, a] at e
  have tie : uniform_electoral_payoff (some (1/2)) [some (1/2), none, none, none, some (1/2)]
      = 1/2 := by norm_num [uniform_electoral_payoff, List.filterMap_cons]
  rw [tie] at e
  cases a with
  | none => norm_num [uniform_electoral_payoff] at e
  | some x =>
    change 0 ≤ x ∧ x ≤ 1 at v
    rcases lt_trichotomy x (1/2) with l | r | g
    · have loss : ¬ uniform_electoral_share [1/2,x] (1/2) ≤ uniform_electoral_share [1/2,x] x := by
        simp [uniform_electoral_share, -one_div, l, not_lt_of_ge l.le, l.ne, Ne.symm l.ne,
          min_eq_left (show (x+1/2)/2 ≤ 1 by linarith),
          max_eq_left (show (0:ℝ) ≤ (1/2+x)/2 by linarith)]
        linarith
      simp [uniform_electoral_payoff, -one_div, loss] at e
      norm_num at e
    · rw [r]
    · have loss : ¬ uniform_electoral_share [1/2,x] (1/2) ≤ uniform_electoral_share [1/2,x] x := by
        simp [uniform_electoral_share, -one_div, g, not_lt_of_ge g.le, g.ne, Ne.symm g.ne,
          min_eq_left (show (1/2+x)/2 ≤ 1 by linarith),
          max_eq_left (show (0:ℝ) ≤ (x+1/2)/2 by linarith)]
        linarith
      simp [uniform_electoral_payoff, -one_div, loss] at e
      norm_num at e
