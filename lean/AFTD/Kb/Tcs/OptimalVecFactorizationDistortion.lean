import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSim
import AFTD.Kb.Tcs.IsUnitBallFactorization

/-!
# optimal_vec_factorization_distortion

Topic: algorithms   Node: 85a20e8cc936

Provenance: formalization of a published result. Source: arXiv:2612.40672:801

The optimal unit-ball vector factorization distortion Delta_vec(n) for normalized Ulam similarity on Equiv.Perm (Fin n), defined as the infimum over D ≥ 1 such that there exists a unit-ball factorization P satisfying Sim(π, σ)/D ≤ P(π, σ) ≤ Sim(π, σ) for all π, σ.
-/

/-- The optimal unit-ball vector factorization distortion Delta_vec(n) for normalized Ulam similarity. -/
noncomputable def optimal_vec_factorization_distortion (n : ℕ) : ℝ := sInf { D : ℝ | 1 ≤ D ∧ ∃ P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ,
    is_unit_ball_factorization n P ∧
    ∀ π σ, ulam_sim n π σ / D ≤ P π σ ∧ P π σ ≤ ulam_sim n π σ }
