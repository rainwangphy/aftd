import AFTD.Prelude

/-!
# preorder_gamma_coeff

Topic: combinatorics   Node: 146cad3db83f

Provenance: formalization of a published result. Source: scout/2611-35499-on-support-enumerators-of-polymatroids.md:813

For a preorder on `Fin n` and a natural number $k$, `preorder_gamma_coeff n k` is the number of pairs $(S, T)$ of disjoint subsets of `Fin n` with $|S| = |T| = k$ such that the induced bipartite subgraph with edges $s \le t$ admits a perfect matching.
-/

/-- The coefficient gamma_k(tau) of the gamma-polynomial of a preorder tau on Fin n: the number of pairs of disjoint k-subsets (S, T) such that G_tau[S, T] has a perfect matching. -/
def preorder_gamma_coeff (n : ℕ) [Preorder (Fin n)] [DecidableRel ((· ≤ ·) : Fin n → Fin n → Prop)] (k : ℕ) : ℕ := (Finset.filter (fun (p : Finset (Fin n) × Finset (Fin n)) => Disjoint p.1 p.2 ∧ p.1.card = k ∧ p.2.card = k ∧
    ∃ e : p.1 ≃ p.2, ∀ s : p.1, (s : Fin n) ≤ (e s : Fin n))
    (Finset.univ ×ˢ Finset.univ)).card
