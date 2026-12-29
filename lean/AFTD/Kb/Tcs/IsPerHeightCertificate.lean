import AFTD.Prelude
import AFTD.Kb.Tcs.CoverageStatus
import AFTD.Kb.Tcs.IsStatusRow
import AFTD.Kb.Tcs.IsStatusCreditRule

/-!
# IsPerHeightCertificate

Topic: online_algorithms   Node: 238233eb2b53

Provenance: formalization of a published result. Source: arXiv:2612.35875, Definition 4.3

A quadruple of real parameters (lam, θ, ν, μ) is a per-height certificate for a credit rule r : List CoverageStatus → ℤ → ℝ if: 0 < θ, 0 ≤ lam, 0 ≤ ν, 0 ≤ μ, and for every status row X containing CoverageStatus.C and every natural index k < X.length, ν * r X (k : ℤ) - μ * (r X ((k : ℤ) - 1) + r X ((k : ℤ) + 1)) ≤ (if X[k] = CoverageStatus.C then lam - θ else -θ).
-/

/-- A per-height certificate (lam, θ, ν, μ) bounds potential change per row. -/
def IsPerHeightCertificate (r : List CoverageStatus → ℤ → ℝ) (lam θ ν μ : ℝ) : Prop :=
  0 < θ ∧ 0 ≤ lam ∧ 0 ≤ ν ∧ 0 ≤ μ ∧
  ∀ X, IsStatusRow X → CoverageStatus.C ∈ X → ∀ (k : ℕ) (hk : k < X.length),
    ν * r X (k : ℤ) - μ * (r X ((k : ℤ) - 1) + r X ((k : ℤ) + 1)) ≤
      if X[k]'hk = CoverageStatus.C then lam - θ else -θ
