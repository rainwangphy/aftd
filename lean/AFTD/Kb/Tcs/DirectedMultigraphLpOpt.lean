import AFTD.Prelude
import AFTD.Kb.Tcs.DeltaPlus
import AFTD.Kb.Tcs.DirectedMultigraphInstance

/-!
# directed_multigraph_lp_opt

Topic: approximation   Node: 99398d9d6da1

Provenance: formalization of a published result. Source: arXiv:2311.09941

For an instance `I : DirectedMultigraphInstance` and a natural number `k : ℕ`, `directed_multigraph_lp_opt I k` is the real infimum (sInf) of `∑ a ∈ I.arcs, I.cost a * z a` over all functions `z : (Fin I.n × Fin I.n) → ℝ` satisfying `∀ a ∈ I.arcs, 0 ≤ z a` and `(k : ℝ) ≤ ∑ a ∈ delta_plus I.arcs S, z a` for every non-empty proper sub-finset `S : Finset (Fin I.n)`.
-/

/-- The optimal value of the LP relaxation for the directed k arc connected multisubgraph problem. -/
noncomputable def directed_multigraph_lp_opt (I : DirectedMultigraphInstance) (k : ℕ) : ℝ := sInf { c | ∃ z : (Fin I.n × Fin I.n) → ℝ,
    (∀ a ∈ I.arcs, 0 ≤ z a) ∧
    (∀ S : Finset (Fin I.n), S.Nonempty → S ≠ Finset.univ →
      (k : ℝ) ≤ ∑ a ∈ delta_plus I.arcs S, z a) ∧
    c = ∑ a ∈ I.arcs, I.cost a * z a }
