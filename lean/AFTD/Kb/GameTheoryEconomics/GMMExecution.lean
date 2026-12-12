import AFTD.Prelude

/-!
# GMMExecution

Topic: social_choice   Node: a5799501aae9

Provenance: formalization of a published result. Source: arXiv:2612.16854 Section 3.1

A structure `GMMExecution` parameterized by types `Agent` and `Item`, bundling:
- a valuation function `v : Agent → Item → ℝ` bounded above by `B : ℝ` (`v i a ≤ B` for all `i, a`);
- an integer parameter `k : ℕ` with `2 ≤ k`;
- a ratio `r : ℝ` with `1 ≤ r`;
- a threshold sequence `tau : ℕ → ℝ` satisfying `tau (ℓ - 1) = r * tau ℓ` for `ℓ ≥ 1` and `B = r * tau 1`;
- distinguished elements `i_star : Agent` and `a_star : Item` with `v i_star a_star = B`;
- a symmetric partial matching (`match_item : Agent → Option Item` and `match_agent : Item → Option Agent`) matching `i_star` to `a_star`;
- timestamp and level functions `step_agent, level_agent : Agent → WithTop ℕ`, with `step_item` and `level_item` defaulting to the matched agent's value or `⊤`;
- base level `level_agent i_star = 0`;
- monotonicity: `level_agent i < level_agent j → step_agent i < step_agent j`;
- lower bound on matches: if `match_item j = Option.some a`, `level_agent j = ℓ`, and `1 ≤ ℓ ≤ k - 1`, then `tau ℓ ≤ v j a`;
- availability property: if `match_item i = Option.some b` and `step_agent i ≤ step_item a`, then `v i a ≤ v i b`;
- threshold invariant: if `1 ≤ ℓ ≤ k - 1`, `(ℓ : WithTop ℕ) < level_agent i`, and `(ℓ : WithTop ℕ) < level_item a`, then `v i a < tau ℓ`.
-/

/-- State and properties of an execution of Geometric Maximal Matching Mechanism 1 after level k-1. -/
structure GMMExecution (Agent Item : Type*) where
  v : Agent → Item → ℝ
  k : ℕ
  hk : 2 ≤ k
  r : ℝ
  hr : 1 ≤ r
  B : ℝ
  top_le_B : ∀ (i : Agent) (a : Item), v i a ≤ B
  tau : ℕ → ℝ
  tau_step : ∀ ℓ, 1 ≤ ℓ → tau (ℓ - 1) = r * tau ℓ
  tau_one : B = r * tau 1
  i_star : Agent
  a_star : Item
  v_i_star : v i_star a_star = B
  match_item : Agent → Option Item
  match_agent : Item → Option Agent
  match_symm : ∀ i a, match_item i = Option.some a ↔ match_agent a = Option.some i
  match_i_star : match_item i_star = Option.some a_star
  step_agent : Agent → WithTop ℕ
  level_agent : Agent → WithTop ℕ
  step_item : Item → WithTop ℕ := fun a =>
    match match_agent a with
    | Option.some j => step_agent j
    | Option.none => ⊤
  level_item : Item → WithTop ℕ := fun a =>
    match match_agent a with
    | Option.some j => level_agent j
    | Option.none => ⊤
  level_i_star : level_agent i_star = (0 : WithTop ℕ)
  level_mono : ∀ i j, level_agent i < level_agent j → step_agent i < step_agent j
  level_match_ge : ∀ j a (ℓ : ℕ), match_item j = Option.some a → level_agent j = (ℓ : WithTop ℕ) →
    1 ≤ ℓ → ℓ ≤ k - 1 → tau ℓ ≤ v j a
  available_le : ∀ i b a, match_item i = Option.some b → step_agent i ≤ step_item a →
    v i a ≤ v i b
  threshold_inv : ∀ (ℓ : ℕ) (i : Agent) (a : Item), 1 ≤ ℓ → ℓ ≤ k - 1 →
    (ℓ : WithTop ℕ) < level_agent i → (ℓ : WithTop ℕ) < level_item a →
    v i a < tau ℓ
