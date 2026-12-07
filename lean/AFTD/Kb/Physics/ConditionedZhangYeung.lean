import AFTD.Prelude
import AFTD.Kb.Physics.CqCondMutualInfo

/-!
# conditioned_zhang_yeung

Topic: quantum_mechanics   Node: 8708c60225ca

Provenance: formalization of a published result. Source: arXiv:2612.06097, eq. (1.2)

The conditioned Zhang-Yeung entropy quantity Z_Q = 2 I(A:B|CQ) + I(A:C|BQ) + I(B:C|AQ) + I(A:B|DQ) + I(C:D|Q) - I(A:B|Q) for four classical bits A,B,C,D and a qubit Q.
-/

/-- Conditioned Zhang-Yeung functional Z_Q. -/
noncomputable def conditioned_zhang_yeung {k : ℕ} (p : Fin k → ℝ) (w : Fin k → Fin 4 → Bool)
    (ψ : Fin k → Fin 2 → ℂ) : ℝ :=
  let A : Finset (Fin 4) := {0}
  let B : Finset (Fin 4) := {1}
  let C : Finset (Fin 4) := {2}
  let D : Finset (Fin 4) := {3}
  2 * cq_cond_mutual_info p w ψ A B C +
  cq_cond_mutual_info p w ψ A C B +
  cq_cond_mutual_info p w ψ B C A +
  cq_cond_mutual_info p w ψ A B D +
  cq_cond_mutual_info p w ψ C D ∅ -
  cq_cond_mutual_info p w ψ A B ∅
