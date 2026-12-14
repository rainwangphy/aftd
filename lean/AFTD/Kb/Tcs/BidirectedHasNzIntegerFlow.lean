import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedIncidence

/-!
# bidirected_has_nz_integer_flow

Topic: graphs   Node: 2a6f98503042

Provenance: original. Related work: OP-3587

A bidirected multigraph admits a nowhere-zero integer flow if there exists an integer edge function that is non-zero on every edge and has net flow zero at every vertex.
-/

/-- A bidirected multigraph admits a nowhere-zero integer flow if there is a divergence-free edge assignment with no zero coordinates. -/
def bidirected_has_nz_integer_flow {V E : Type*} [Fintype E] [DecidableEq V]
    (G : BidirectedMultigraph V E) : Prop :=
  ∃ φ : E → ℤ, (∀ v : V, ∑ e : E, bidirected_incidence G e v * φ e = 0) ∧ (∀ e : E, φ e ≠ 0)
