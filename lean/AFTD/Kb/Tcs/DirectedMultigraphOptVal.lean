import AFTD.Prelude
import AFTD.Kb.Tcs.DeltaPlus
import AFTD.Kb.Tcs.DirectedMultigraphInstance

/-!
# directed_multigraph_opt_val

Topic: approximation   Node: dff4f2a9bbdd

Provenance: formalization of a published result. Source: arXiv:2311.09941

For an instance `I : DirectedMultigraphInstance` and a natural number `k : ℕ`, `directed_multigraph_opt_val I k` is the real infimum (sInf) of `∑ a ∈ I.arcs, I.cost a * (z a : ℝ)` over all functions `z : (Fin I.n × Fin I.n) → ℕ` satisfying `k ≤ ∑ a ∈ delta_plus I.arcs S, z a` for every non-empty proper sub-finset `S : Finset (Fin I.n)`.
-/

/-- The optimal integral value for the directed k arc connected multisubgraph problem. -/
noncomputable def directed_multigraph_opt_val (I : DirectedMultigraphInstance) (k : ℕ) : ℝ := sInf { c | ∃ z : (Fin I.n × Fin I.n) → ℕ,
    (∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
      k ≤ ∑ a ∈ delta_plus I.arcs S, z a) ∧
    c = ∑ a ∈ I.arcs, I.cost a * (z a : ℝ) }
