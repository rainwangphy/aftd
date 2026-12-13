import AFTD.Prelude

/-!
# satisfies_psc

Topic: social_choice   Node: 2003ec07a8e0

Provenance: formalization of a published result. Source: arXiv:2612.13647, Section 2

A committee W of candidates satisfies Proportionality for Solid Coalitions (PSC) for target size k if for every natural number ℓ, every group of voters S that is ℓ-large (|S| * k ≥ ℓ * |V|) and solid over a candidate subset T (every voter in S strictly prefers every candidate in T to every candidate outside T) satisfies |W ∩ T| ≥ min(ℓ, |T|).
-/

/-- A committee W satisfies Proportionality for Solid Coalitions (PSC) if any ℓ-large group S solid over T has |W ∩ T| ≥ min(ℓ, |T|). -/
def satisfies_psc {V C : Type*} [Fintype V] [DecidableEq C]
    (P : V → C → C → Prop) (k : ℕ) (W : Finset C) : Prop := ∀ (ℓ : ℕ) (S : Finset V) (T : Finset C),
    S.card * k ≥ ℓ * Fintype.card V →
    (∀ i ∈ S, ∀ a ∈ T, ∀ b : C, b ∉ T → P i a b) →
    (W ∩ T).card ≥ min ℓ T.card
