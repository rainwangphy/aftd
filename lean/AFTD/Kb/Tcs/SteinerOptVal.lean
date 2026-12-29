import AFTD.Prelude
import AFTD.Kb.Tcs.SteinerOptFeasible

/-!
# steiner_opt_val

Topic: approximation   Node: 9a98948c4c77

Provenance: formalization of a published result. Source: Jain, Combinatorica 21(1):39-60 (2001)

For a simple graph G on a finite type V with decidable equality, edge costs c : Sym2 V → ℝ, terminal pairs P : Finset (Sym2 V), and demand k : ℕ, steiner_opt_val G c P k is the infimum of ∑ e ∈ G.edgeFinset, c e * (z e : ℝ) over all z : Sym2 V → ℕ satisfying steiner_opt_feasible G P k z.
-/

open Classical in
/-- The optimal integer value OPT_k(G, c, P) for uniform demand k. -/
noncomputable def steiner_opt_val {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (P : Finset (Sym2 V)) (k : ℕ) : ℝ := sInf { v | ∃ z : Sym2 V → ℕ, steiner_opt_feasible G P k z ∧ v = ∑ e ∈ G.edgeFinset, c e * (z e : ℝ) }
