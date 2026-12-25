import AFTD.Prelude

/-!
# mr_grid_code_h

Topic: information   Node: 9ccaed95a29a

Provenance: formalization of a published result. Source: arXiv:2612.39280, Section 2, line 269; Gopalan et al. 2017

The condition that a global parity tensor $\Lambda : \mathrm{Fin}\,m \to \mathrm{Fin}\,n \to \mathrm{Fin}\,h \to F$ over a field $F$ defines a maximally recoverable grid code for topology $T_{m \times n}(1, 1, h)$: for every nonzero matrix $x : \mathrm{Fin}\,m \to \mathrm{Fin}\,n \to F$ with zero row sums ($\sum_{j} x_{i,j} = 0$) and zero column sums ($\sum_{i} x_{i,j} = 0$), if the bipartite support graph of $x$ in $K_{m,n}$ has first Betti number $|E| + \kappa - (m + n) \le h$, then the global parity syndrome $\ell \mapsto \sum_{i,j} x_{i,j} \Lambda_{i,j,\ell}$ is nonzero.
-/

open SimpleGraph in
open Classical in
/-- Maximally recoverable grid code condition for topology T_{m x n}(1, 1, h). -/
def mr_grid_code_h (m n h : ℕ) {F : Type*} [Field F]
    (Λ : Fin m → Fin n → Fin h → F) : Prop :=
  let betti : Finset (Fin m × Fin n) → ℤ := fun E =>
    let G : SimpleGraph (Sum (Fin m) (Fin n)) := {
      Adj := fun u v => match u, v with
        | Sum.inl r, Sum.inr c => (r, c) ∈ E
        | Sum.inr c, Sum.inl r => (r, c) ∈ E
        | _, _ => False
      symm := ⟨by intro u v h; cases u <;> cases v <;> simp_all⟩
      loopless := ⟨by intro u h; cases u <;> simp_all⟩
    }
    (E.card : ℤ) + (Fintype.card G.ConnectedComponent : ℤ) - ((m : ℤ) + (n : ℤ))
  ∀ x : Fin m → Fin n → F,
    (∀ i, ∑ j, x i j = 0) →
    (∀ j, ∑ i, x i j = 0) →
    x ≠ 0 →
    betti (Finset.filter (fun p => x p.1 p.2 ≠ 0) Finset.univ) ≤ h →
    (fun ℓ => ∑ i, ∑ j, x i j * Λ i j ℓ) ≠ 0
