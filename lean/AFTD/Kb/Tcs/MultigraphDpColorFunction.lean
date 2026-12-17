import AFTD.Prelude
import AFTD.Kb.Tcs.Multigraph

/-!
# multigraph_dp_color_function

Topic: graphs   Node: 5bd900c2f6fc

Provenance: formalization of a published result. Source: arXiv:2612.22875 Section 1.2

The DP color function P_DP(G, m) of a multigraph G on a finite vertex type V is the minimum number of valid colorings over all full m-fold covers of G.
-/

/-- The DP color function of a multigraph: the minimum number of colorings over all full m-fold covers. -/
noncomputable def multigraph_dp_color_function {V : Type*} [Fintype V] (G : Multigraph V) (m : ℕ) : ℕ :=
  let Cover := { perm : (u v : V) → Fin (G.mult u v) → Equiv.Perm (Fin m) //
    ∀ (u v : V) (i : Fin (G.mult u v)), perm v u (Fin.cast (G.symm u v) i) = (perm u v i).symm }
  let IsColoring (cov : Cover) (c : V → Fin m) : Prop :=
    ∀ (u v : V) (i : Fin (G.mult u v)), c v ≠ cov.1 u v i (c u)
  sInf {k : ℕ | ∃ cov : Cover, Nat.card {c : V → Fin m // IsColoring cov c} = k}
