import AFTD.Prelude
import AFTD.Kb.Tcs.ClusterEditingDistance
import AFTD.Kb.Tcs.P3Count

/-!
# cluster_editing_has_asymptotic_pair

Topic: graphs   Node: 2e969286b151

Provenance: formalization of a published result. Source: arXiv:2612.12043, Section 5, equation (5.4)

A pair of real numbers (δ, p) satisfies `cluster_editing_has_asymptotic_pair δ p` if there exists a sequence of simple graphs G_n on vertex types Fin n such that the sequence (cluster_editing_distance (G_n) : ℝ) / n^2 tends to δ as n → ∞ and the sequence (p3_count (G_n) : ℝ) / n^3 tends to p as n → ∞.
-/

/-- Predicate asserting that (δ, p) is achievable as the asymptotic limit of (τ(G_n)/n^2, P(G_n)/n^3). -/
def cluster_editing_has_asymptotic_pair (δ p : ℝ) : Prop := ∃ G : (n : ℕ) → SimpleGraph (Fin n),
    Filter.Tendsto (fun n => (cluster_editing_distance (G n) : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds δ) ∧
    Filter.Tendsto (fun n => (p3_count (G n) : ℝ) / (n : ℝ) ^ 3) Filter.atTop (nhds p)
