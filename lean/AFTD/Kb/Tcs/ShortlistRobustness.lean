import AFTD.Prelude
import AFTD.Kb.Tcs.ShortlistRuleFamily
import AFTD.Kb.Tcs.ShortlistAdviceIsCorrect
import AFTD.Kb.Tcs.CandSelectProb
import AFTD.Kb.Tcs.ShortlistAdvice

/-!
# shortlist_robustness

Topic: online_algorithms   Node: a1b540eff69a

Provenance: formalization of a published result. Source: arXiv:2612.14669

For shortlist size ℓ : ℕ, the shortlist robustness ratio shortlist_robustness ℓ is the supremum over all ShortlistRuleFamily ℓ that are perfectly consistent (selecting adv.distinguished with probability 1 whenever v is positive, injective, and satisfies shortlist_advice_is_correct adv v) of the infimum over all n with ℓ + 1 ≤ n, advice adv : ShortlistAdvice n ℓ, positive injective value functions v : Fin n → ℝ, and candidate i_star maximizing v, of cand_select_prob (family n hn adv) v i_star.
-/

/-- The robustness ratio R_ℓ: supremum over consistent rule families of the infimum probability of selecting the maximum. -/
noncomputable def shortlist_robustness (ℓ : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (family : ShortlistRuleFamily ℓ),
    (∀ (n : ℕ) (hn : ℓ + 1 ≤ n) (adv : ShortlistAdvice n ℓ) (v : Fin n → ℝ),
      (∀ i, 0 < v i) → Function.Injective v → shortlist_advice_is_correct adv v →
        cand_select_prob (family n hn adv) v adv.distinguished = 1) ∧
    r = sInf { s : ℝ | ∃ (n : ℕ) (hn : ℓ + 1 ≤ n) (adv : ShortlistAdvice n ℓ)
      (v : Fin n → ℝ) (i_star : Fin n),
        (∀ i, 0 < v i) ∧ Function.Injective v ∧ (∀ i, v i ≤ v i_star) ∧
        s = cand_select_prob (family n hn adv) v i_star } }
