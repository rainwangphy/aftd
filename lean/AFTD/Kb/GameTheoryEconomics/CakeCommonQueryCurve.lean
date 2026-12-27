import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeCommonCertificate
import AFTD.Kb.GameTheoryEconomics.CakeIntervalCover
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.CakeRealWeightIntervalCover
import AFTD.Kb.GameTheoryEconomics.CakeRealCommonCertificateOfProtocol
import AFTD.Kb.GameTheoryEconomics.CakeProtocolOfCommonCertificate
import AFTD.Kb.GameTheoryEconomics.CakeCommonCertificateOfProtocol
import AFTD.Kb.GameTheoryEconomics.CakeIntervalCoverOfRealCover
import AFTD.Kb.GameTheoryEconomics.CakeCommonCertificateOfRealCertificate

/-!
# cake_common_query_curve

Topic: fair_division   Node: d5a63cb77709

Provenance: original. Related work: Original certificate characterization for the general cost curve left open in Grenfell, The first query saving in envy-free cake cutting, https://hexagonmath.org/pdf/2612.03429v1, §§1, 6, 10. Here outputs are finite interval partitions. Follow-up to cake_finite_query_game_criterion.

For every natural n ≥ 2, natural T and real ε > 0, cake_common_certificate n T ε holds if and only if a single deterministic RwCakeProtocol n gives a complete finite interval allocation with additive envy at most ε on every is_cake_profile μ and every legal run, with no cap per agent. Use cake_budget_guarantee with safe true, so every reached Cut has nonnegative start and a legal point answer. On every profile where all the measures μ i are equal, every run must use at most T queries in total, counting Eval and Cut. There is no uniform budget required on other profiles.
-/

theorem cake_common_query_curve (n T : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    (∃ p : RwCakeProtocol n, ∀ μ, is_cake_profile μ →
      cake_budget_guarantee ε ⊤ true μ p (fun q _ => (∀ i j, μ i = μ j) → q ≤ T)) ↔
    cake_common_certificate n T ε := by
  exact ⟨cake_common_certificate_of_protocol n T hn ε he,
    cake_protocol_of_common_certificate n T hn ε he⟩
