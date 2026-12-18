import AFTD.Prelude

/-!
# is_directional_affine_disperser

Topic: circuits   Node: ee9f3bf44e45

Provenance: formalization of a published result. Source: arXiv:2612.22834 Section 2, Preliminaries

A Boolean function $f \colon \mathbb{F}_2^n \to \mathbb{F}_2$ is a $k$-directional affine disperser if for every affine subspace $V \subseteq \mathbb{F}_2^n$ with dimension at least $k$ and every non-zero direction $h$ in the direction space of $V$, there exist points $x, y \in V$ such that $f(x) + f(x+h) \neq f(y) + f(y+h)$.
-/

/-- A Boolean function is a k-directional affine disperser if its directional derivative along any non-zero direction of any affine subspace of dimension at least k is non-constant. -/
def is_directional_affine_disperser {n : ℕ} (k : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
    k ≤ Module.finrank (ZMod 2) V.direction →
    ∀ (h : Fin n → ZMod 2), h ∈ V.direction → h ≠ 0 →
      ∃ x ∈ V, ∃ y ∈ V, f x + f (x + h) ≠ f y + f (y + h)
