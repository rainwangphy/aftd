import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGame
import AFTD.Kb.GameTheoryEconomics.CakeMassStop
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.CakeHungryProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuaranteeSafeMono
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGameThreshold
import AFTD.Kb.GameTheoryEconomics.CakeMassSplitGameToProtocol
import AFTD.Kb.GameTheoryEconomics.CakeProtocolHungryToMassSplitGame

/-!
# cake_cut_minimax_threshold

Topic: fair_division   Node: 3d98a18dae3f

Provenance: original. Related work: Original follow-up to cake_finite_query_game_criterion (OP-4191). Compare strict mediation in https://www.ijcai.org/Proceedings/15/Papers/074.pdf, Definition 1 and Lemma 2, and the RW+ model in https://arxiv.org/pdf/1705.02946, §8.

For every positive natural n, natural B and cap C in WithTop ℕ with C ≥ 1, there is a rational v between 0 and 1 inclusive with reduced denominator at most 2^(2^(nB+2)). For every nonnegative real ε each of the following is equivalent to v ≤ ε.
(1) The game cake_mass_split_game ε C with budget B is won from the singleton list whose column is identically one on Fin n.
(2) There is a single RwCakeProtocol n whose every legal run for every cake_hungry_profile uses at most B Cuts and gives a complete allocation with at most C cells per agent and additive envy at most ε. There is no bound on the number of Eval queries. Use cake_budget_guarantee with safe false, so failed Cuts are allowed and counted.
(3) There is a single RwCakeProtocol n of depth at most nB on every path (rw_cake_queries_le) whose every legal run for every is_cake_profile uses at most B Cuts and gives the same error and cap guarantees. Use cake_budget_guarantee with safe true, so every reached Cut starts at a nonnegative point and has a legal point reply.
-/

theorem cake_cut_minimax_threshold (n B : ℕ) (hn : 0 < n) (C : WithTop ℕ) (hc : 1 ≤ C) :
    ∃ v : ℚ, 0 ≤ v ∧ v ≤ 1 ∧ v.den ≤ 2 ^ (2 ^ (n*B+2) : ℕ) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        ((v : ℝ) ≤ ε ↔ cake_mass_split_game ε C B [fun _ : Fin n => (1 : ℝ)]) ∧
        ((v : ℝ) ≤ ε ↔ ∃ p : RwCakeProtocol n, ∀ μ, cake_hungry_profile μ →
          cake_budget_guarantee ε C false μ p (fun _ b => b ≤ B)) ∧
        ((v : ℝ) ≤ ε ↔ ∃ p : RwCakeProtocol n, rw_cake_queries_le (n*B) p ∧
          ∀ μ, is_cake_profile μ → cake_budget_guarantee ε C true μ p (fun _ b => b ≤ B)) := by
  obtain ⟨v,z,o,d,g⟩ := cake_mass_split_game_threshold n B hn C hc
  refine ⟨v,z,o,d,fun ε hε => ?_⟩
  have upper := fun hv => cake_mass_split_game_to_protocol n B C ε hε ((g ε hε).mp hv)
  have lower := fun h => (g ε hε).mpr (cake_protocol_hungry_to_mass_split_game n B C ε hε h)
  have restrict (p : RwCakeProtocol n)
      (h : ∀ μ, is_cake_profile μ → cake_budget_guarantee ε C true μ p (fun _ b => b ≤ B)) :
      ∀ μ, cake_hungry_profile μ → cake_budget_guarantee ε C false μ p (fun _ b => b ≤ B) :=
    fun μ hm => cake_budget_guarantee_safe_mono ε C μ p _ (h μ hm.1)
  refine ⟨g ε hε,⟨?_,lower⟩,⟨upper,?_⟩⟩
  · intro hv
    obtain ⟨p,_,h⟩ := upper hv
    exact ⟨p,restrict p h⟩
  rintro ⟨p,_,h⟩
  exact lower ⟨p,restrict p h⟩
