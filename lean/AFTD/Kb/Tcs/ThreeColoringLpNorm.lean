import AFTD.Prelude
import AFTD.Kb.Tcs.ThreeColoringB
import AFTD.Kb.Tcs.ThreeColoringExpect

/-!
# three_coloring_lp_norm

Topic: combinatorics   Node: 640455fd7794

Provenance: formalization of a published result. Source: scout/2612-33642-a-nearly-linear-bound-for-the-intersection-spectrum-of-3-ch.md:176

For $q \in \mathbb{R}$ and a function $f : \mathcal{P}(V) \to \mathbb{R}$, the $L^q$ norm $\lVert f \rVert_q$ is defined as $(\mathbb{E}[|f(B_0)|^q])^{1/q}$, where the expectation is taken over uniform random 3-colorings of $V$ and $B_0 = three\_coloring\_b(0, c)$.
-/

/-- The L^q norm of a function on subsets of V under the random coloring set B_0. -/
noncomputable def three_coloring_lp_norm {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℝ) (f : Finset V → ℝ) : ℝ := (three_coloring_expect (fun c => |f (three_coloring_b 0 c)| ^ q)) ^ (1 / q)
