import AFTD.Prelude
import AFTD.Kb.Tcs.HasDegreeLe

/-!
# is_degree_equivalent

Topic: cryptography   Node: e4c5f12273e5

Provenance: formalization of a published result. Source: arXiv:2612.07480 Definition 2.1

Two functions F, G from (ZMod 2)^n to (ZMod 2)^m are degree-r equivalent if there exist affine permutations A₁ of (ZMod 2)^n and A₂ of (ZMod 2)^m, and a function R from (ZMod 2)^n to (ZMod 2)^m whose coordinate functions all have algebraic degree at most r, such that F(x) = A₂(G(A₁(x))) + R(x) for all x.
-/

/-- Two vectorial Boolean functions are degree-r equivalent if they differ by affine permutations on domain and codomain and addition of a function of algebraic degree at most r. -/
def is_degree_equivalent {n m : ℕ} (F G : (Fin n → ZMod 2) → Fin m → ZMod 2) (r : ℕ) : Prop := ∃ (A₁ : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] Fin n → ZMod 2)
    (A₂ : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] Fin m → ZMod 2)
    (R : (Fin n → ZMod 2) → Fin m → ZMod 2),
    (∀ j : Fin m, has_degree_le (fun x => R x j) r) ∧ ∀ x, F x = A₂ (G (A₁ x)) + R x
