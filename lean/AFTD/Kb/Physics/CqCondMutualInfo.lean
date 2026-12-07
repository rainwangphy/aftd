import AFTD.Prelude
import AFTD.Kb.Physics.CqSubsystemEntropy

/-!
# cq_cond_mutual_info

Topic: quantum_mechanics   Node: 5892309e0f93

Provenance: formalization of a published result. Source: arXiv:2612.06097, eq. (1.2)

Conditional mutual information I(X : Y | Z Q) = S(X Z Q) + S(Y Z Q) - S(Z Q) - S(X Y Z Q) for subsets of classical registers conditioned on the qubit register Q.
-/

/-- Conditional mutual information I(X : Y | Z Q). -/
noncomputable def cq_cond_mutual_info {k : ℕ} (p : Fin k → ℝ) (w : Fin k → Fin 4 → Bool)
    (ψ : Fin k → Fin 2 → ℂ) (X Y Z : Finset (Fin 4)) : ℝ :=
  cq_subsystem_entropy p w ψ (X ∪ Z) +
  cq_subsystem_entropy p w ψ (Y ∪ Z) -
  cq_subsystem_entropy p w ψ Z -
  cq_subsystem_entropy p w ψ (X ∪ Y ∪ Z)
