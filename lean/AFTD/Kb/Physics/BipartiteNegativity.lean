import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixTraceNorm

/-!
# bipartite_negativity

Topic: quantum_mechanics   Node: 118bdbdc65c7

Provenance: formalization of a published result. Source: Vidal and Werner, Phys. Rev. A 65 (2002), 032314

The negativity of a bipartite quantum state ρ on A ⊗ B is defined as (‖ρ^{T_A}‖₁ - 1)/2, where ρ^{T_A} is the partial transpose on subsystem A and ‖·‖₁ is the trace norm.
-/

/-- The negativity N(ρ) = (‖ρ^{T_A}‖₁ - 1) / 2 of a bipartite density matrix. -/
noncomputable def bipartite_negativity {u v : Type*} [Fintype u] [Fintype v]
    (ρ : Matrix (u × v) (u × v) ℂ) : ℝ := (Matrix.traceNorm (Matrix.of (fun (p q : u × v) => ρ (q.1, p.2) (p.1, q.2))) - 1) / 2
