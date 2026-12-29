import AFTD.Prelude
import AFTD.Kb.Tcs.SteinerLpFeasible

/-!
# steiner_lp_val

Topic: approximation   Node: 2b7dc74cbef7

Provenance: formalization of a published result. Source: Jain, Combinatorica 21(1):39-60 (2001)

For a simple graph G on a finite type V with decidable equality, edge costs c : Sym2 V → ℝ, terminal pairs P : Finset (Sym2 V), and demand k : ℕ, steiner_lp_val G c P k is the real infimum sInf of the set { v | ∃ x : Sym2 V → ℝ, steiner_lp_feasible G P k x ∧ v = ∑ e ∈ G.edgeFinset, c e * x e } of objective values of feasible fractional solutions.
-/

open Classical in
/-- The optimal fractional cut LP value LP_k(G, c, P) for uniform demand k. -/
noncomputable def steiner_lp_val {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (P : Finset (Sym2 V)) (k : ℕ) : ℝ := sInf { v | ∃ x : Sym2 V → ℝ, steiner_lp_feasible G P k x ∧ v = ∑ e ∈ G.edgeFinset, c e * x e }
