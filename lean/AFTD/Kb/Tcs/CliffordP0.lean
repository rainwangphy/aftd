import AFTD.Prelude
import AFTD.Kb.Tcs.CliffordJ

/-!
# cliffordP0

Topic: quantum   Node: c03ca5c1ec66

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (18)

The rank-half projection matrix P_0 = (1/2)(I + J) onto the +1 eigenspace of J on n qubits.
-/

/-- The rank-half projection matrix P_0 = (1/2)(I + J) onto the +1 eigenspace of J on n qubits. -/
noncomputable def cliffordP0 (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (1 / 2 : ℂ) • (1 + cliffordJ n)
