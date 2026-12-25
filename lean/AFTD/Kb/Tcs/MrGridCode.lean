import AFTD.Prelude

/-!
# mr_grid_code

Topic: information   Node: 481b731d2f16

Provenance: formalization of a published result. Source: scout/2612-39280-an-unbounded-characteristic-gap-for-maximally-recoverable-g.md:271

A global parity matrix $\Lambda$ over an additive abelian group defines a maximally recoverable grid code for topology $T_{m \times n}(1, 1, 1)$ if and only if for every cycle length $k \ge 2$, every injective sequence of $k$ rows, and every injective sequence of $k$ columns, the alternating cycle sum $\sum_{i=0}^{k-1} (\Lambda_{r_i, c_i} - \Lambda_{r_{i+1}, c_i})$ is nonzero.
-/

/-- Maximally recoverable grid code condition for a global parity matrix on an m by n grid with one local parity check per row and per column. -/
def mr_grid_code (m n : ℕ) {F : Type*} [AddCommGroup F] (Λ : Fin m → Fin n → F) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k),
    ∀ (r : Fin k → Fin m) (_hr : Function.Injective r)
      (c : Fin k → Fin n) (_hc : Function.Injective c),
      haveI : NeZero k := ⟨by omega⟩
      ∑ i : Fin k, (Λ (r i) (c i) - Λ (r (i + 1)) (c i)) ≠ 0
