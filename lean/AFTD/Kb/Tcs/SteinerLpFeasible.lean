import AFTD.Prelude
import AFTD.Kb.Tcs.SteinerSeparates
import AFTD.Kb.Tcs.SteinerCutEdges

/-!
# steiner_lp_feasible

Topic: approximation   Node: 78c99d7e7142

Provenance: formalization of a published result. Source: Jain, Combinatorica 21(1):39-60 (2001)

For a simple graph G on a finite type V with decidable equality, a finite set P : Finset (Sym2 V) of terminal pairs, and demand k : ℕ, steiner_lp_feasible G P k x asserts that x : Sym2 V → ℝ is nonnegative (0 ≤ x e for all e) and satisfies ∑ e ∈ steiner_cut_edges G S, x e ≥ (k : ℝ) for every vertex subset S : Finset V that separates P.
-/

/-- Feasibility for the fractional cut LP relaxation with uniform demand k. -/
def steiner_lp_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : Finset (Sym2 V)) (k : ℕ) (x : Sym2 V → ℝ) : Prop := (∀ e, 0 ≤ x e) ∧
  (∀ S : Finset V, steiner_separates P S → (k : ℝ) ≤ ∑ e ∈ steiner_cut_edges G S, x e)
