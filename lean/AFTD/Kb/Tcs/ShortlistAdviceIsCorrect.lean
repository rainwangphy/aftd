import AFTD.Prelude
import AFTD.Kb.Tcs.ShortlistAdvice

/-!
# shortlist_advice_is_correct

Topic: online_algorithms   Node: 000b48d6034b

Provenance: formalization of a published result. Source: arXiv:2612.14669

Given n, ℓ : ℕ, shortlist advice adv : ShortlistAdvice n ℓ, and a value assignment v : Fin n → ℝ, shortlist_advice_is_correct adv v asserts that v adv.distinguished = adv.pred_max, every other candidate i ≠ adv.distinguished satisfies v i < adv.pred_max, and there exists b ∈ adv.shortlist such that v b = adv.pred_runner_up and all other candidates i distinct from adv.distinguished and b satisfy v i < adv.pred_runner_up.
-/

/-- Whether candidate values satisfy the shortlist advice (maximum at distinguished candidate, runner-up in shortlist). -/
def shortlist_advice_is_correct {n ℓ : ℕ} (adv : ShortlistAdvice n ℓ) (v : Fin n → ℝ) : Prop :=
  v adv.distinguished = adv.pred_max ∧
  (∀ i, i ≠ adv.distinguished → v i < adv.pred_max) ∧
  (∃ b ∈ adv.shortlist, v b = adv.pred_runner_up ∧ ∀ i, i ≠ adv.distinguished → i ≠ b → v i < adv.pred_runner_up)
