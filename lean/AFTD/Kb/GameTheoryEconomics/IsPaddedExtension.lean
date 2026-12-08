import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ThreeSidedCyclicMarket

/-!
# is_padded_extension

Topic: matching_markets   Node: 50bf1c399ec7

Provenance: formalization of a published result. Source: arXiv:2612.06382 Proposition F

An instance I_plus on Option α is a padded extension of instance I on α if: (1) each new agent (none) ranks the corresponding new agent strictly higher than any old agent; (2) every old agent ranks the corresponding new agent strictly lower than any old agent; and (3) all old agents rank one another in the same relative order as in I.
-/

/-- A padded extension of a three-sided cyclic market adding one agent to each side satisfying conditions (1)-(3). -/
def is_padded_extension {α : Type*} (I : ThreeSidedCyclicMarket α)
    (I_plus : ThreeSidedCyclicMarket (Option α)) : Prop := (∀ w : α, (I_plus.pref_m none).lt (some w) none) ∧
  (∀ d : α, (I_plus.pref_w none).lt (some d) none) ∧
  (∀ m : α, (I_plus.pref_d none).lt (some m) none) ∧
  (∀ (m : α) (w : α), (I_plus.pref_m (some m)).lt none (some w)) ∧
  (∀ (w : α) (d : α), (I_plus.pref_w (some w)).lt none (some d)) ∧
  (∀ (d : α) (m : α), (I_plus.pref_d (some d)).lt none (some m)) ∧
  (∀ (m : α) (w₁ w₂ : α), (I_plus.pref_m (some m)).lt (some w₁) (some w₂) ↔ (I.pref_m m).lt w₁ w₂) ∧
  (∀ (w : α) (d₁ d₂ : α), (I_plus.pref_w (some w)).lt (some d₁) (some d₂) ↔ (I.pref_w w).lt d₁ d₂) ∧
  (∀ (d : α) (m₁ m₂ : α), (I_plus.pref_d (some d)).lt (some m₁) (some m₂) ↔ (I.pref_d d).lt m₁ m₂)
