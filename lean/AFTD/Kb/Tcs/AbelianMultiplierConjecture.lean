import AFTD.Prelude
import AFTD.Kb.Tcs.IsDifferenceSet
import AFTD.Kb.Tcs.IsDifferenceSetMultiplier

/-!
# abelian_multiplier_conjecture

Topic: combinatorics   Node: 19c7c33d7530

Provenance: formalization of a published result. Source: arXiv:2612.07668 Conjecture 3, p. 3

The Multiplier Conjecture states that for every finite additive abelian group G and every (v, k, λ)-difference set D in G, every prime ℓ dividing k - λ that does not divide v is a multiplier of D.
-/

/-- The Multiplier Conjecture for abelian difference sets. -/
def abelian_multiplier_conjecture : Prop := ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (D : Finset G) (v k lambda : ℕ),
    is_difference_set D v k lambda →
    ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ (k - lambda) → ¬ (ℓ ∣ v) →
    is_difference_set_multiplier D (ℓ : ℤ)
