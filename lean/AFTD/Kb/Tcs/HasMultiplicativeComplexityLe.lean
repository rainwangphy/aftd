import AFTD.Prelude

/-!
# has_multiplicative_complexity_le

Topic: circuits   Node: 67c9e8600c13

Provenance: formalization of a published result. Source: arXiv:2612.22834 Section 1 and Section 2

A function $T \colon \mathbb{F}_2^n \to \mathbb{F}_2^d$ has multiplicative complexity at most $s$ if there exists a sequence of $s$ gate functions $g_0, \dots, g_{s-1} \colon \mathbb{F}_2^n \to \mathbb{F}_2$ such that each gate $g_i$ is the product of two functions, each of which is given by an affine map from $\mathbb{F}_2^n$ to $\mathbb{F}_2$ plus an $\mathbb{F}_2$-linear combination of earlier gates $g_j$ with $j < i$, and each coordinate function of $T$ is given by an affine map from $\mathbb{F}_2^n$ to $\mathbb{F}_2$ plus an $\mathbb{F}_2$-linear combination of the gates $g_0, \dots, g_{s-1}$.
-/

/-- A multi-output Boolean function has multiplicative complexity at most s if it can be computed using s binary AND gates with affine combinations over F_2. -/
def has_multiplicative_complexity_le {n d : ℕ}
    (T : (Fin n → ZMod 2) → (Fin d → ZMod 2)) (s : ℕ) : Prop :=
  ∃ (g : Fin s → ((Fin n → ZMod 2) → ZMod 2)),
    (∀ (i : Fin s), ∃ (LA RA : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) (c d' : Fin s → ZMod 2),
      (∀ j, ¬(j.val < i.val) → c j = 0) ∧
      (∀ j, ¬(j.val < i.val) → d' j = 0) ∧
      ∀ x, g i x = (LA x + ∑ j : Fin s, c j * g j x) * (RA x + ∑ j : Fin s, d' j * g j x)) ∧
    (∀ (k : Fin d), ∃ (TA : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) (w : Fin s → ZMod 2),
      ∀ x, T x k = TA x + ∑ j : Fin s, w j * g j x)
