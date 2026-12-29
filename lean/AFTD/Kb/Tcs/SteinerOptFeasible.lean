import AFTD.Prelude
import AFTD.Kb.Tcs.SteinerSeparates
import AFTD.Kb.Tcs.SteinerCutEdges

/-!
# steiner_opt_feasible

Topic: approximation   Node: 2917a87fe2b7

Provenance: formalization of a published result. Source: Jain, Combinatorica 21(1):39-60 (2001)

For a simple graph G on a finite type V with decidable equality, a finite set P : Finset (Sym2 V) of terminal pairs, and demand k : ℕ, steiner_opt_feasible G P k z asserts that z : Sym2 V → ℕ satisfies k ≤ ∑ e ∈ steiner_cut_edges G S, z e for every vertex subset S : Finset V separating P.
-/

/-- Feasibility for the integer cut formulation of uniform demand k Steiner forest. -/
def steiner_opt_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : Finset (Sym2 V)) (k : ℕ) (z : Sym2 V → ℕ) : Prop := ∀ S : Finset V, steiner_separates P S → k ≤ ∑ e ∈ steiner_cut_edges G S, z e
