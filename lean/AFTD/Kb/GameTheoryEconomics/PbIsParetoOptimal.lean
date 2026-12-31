import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PbIsPartition
import AFTD.Kb.GameTheoryEconomics.PbBundleVal

/-!
# pb_is_pareto_optimal

Topic: fair_division   Node: b5b37aacc270

Provenance: formalization of a published result. Source: arXiv:2612.48002 Definition 1

Given a finite type G with decidable equality and n agents indexed by Fin n, an allocation X : Fin n → Finset G is Pareto optimal under valuation profile v : Fin n → G → ℝ if there does not exist any partition allocation Y : Fin n → Finset G satisfying pb_is_partition Y such that every agent i : Fin n satisfies pb_bundle_val (v i) (X i) ≤ pb_bundle_val (v i) (Y i) and some agent i : Fin n satisfies pb_bundle_val (v i) (X i) < pb_bundle_val (v i) (Y i).
-/

/-- An allocation is Pareto optimal under additive valuations v. -/
def pb_is_pareto_optimal {n : ℕ} {G : Type*} [DecidableEq G] [Fintype G]
    (v : Fin n → G → ℝ) (X : Fin n → Finset G) : Prop := ¬ ∃ Y : Fin n → Finset G, pb_is_partition Y ∧
    (∀ i : Fin n, pb_bundle_val (v i) (X i) ≤ pb_bundle_val (v i) (Y i)) ∧
    (∃ i : Fin n, pb_bundle_val (v i) (X i) < pb_bundle_val (v i) (Y i))
