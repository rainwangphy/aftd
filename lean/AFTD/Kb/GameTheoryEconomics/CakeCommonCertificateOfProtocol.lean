import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeCommonCertificate
import AFTD.Kb.GameTheoryEconomics.CakeBudgetGuarantee
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.CakeRealCommonCertificateOfProtocol
import AFTD.Kb.GameTheoryEconomics.CakeCommonCertificateOfRealCertificate

/-!
# cake_common_certificate_of_protocol

Topic: fair_division   Node: 99042f65c029

Provenance: helper lemma. step towards cake_common_query_curve

For every natural n ≥ 2, natural T and real ε > 0, if there exists a deterministic RwCakeProtocol n satisfying cake_budget_guarantee with safe true and query bound at most T on all profiles with identical measures, then cake_common_certificate n T ε holds.
-/

/-- An RwCakeProtocol with budget guarantee on common profiles yields a cake_common_certificate. -/
theorem cake_common_certificate_of_protocol (n T : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε)
    (h : ∃ p : RwCakeProtocol n, ∀ μ, is_cake_profile μ →
      cake_budget_guarantee ε ⊤ true μ p (fun q _ => (∀ i j, μ i = μ j) → q ≤ T)) :
    cake_common_certificate n T ε := by
  exact cake_common_certificate_of_real_certificate n T hn ε he
    (cake_real_common_certificate_of_protocol n T hn ε he h)
