import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankingKendallTau
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors

/-!
# ordinal_ef1_profile_edge

Topic: fair_division   Node: 3204872e6cf0

Provenance: helper lemma. OP-4471. Proposed here after OP-4259. Compare Konev et al., https://arxiv.org/abs/2612.18859 §2 on allocation distance, and https://arxiv.org/abs/2009.04556 on coupling sensitivity in matching. This question asks for simultaneous guarantees in two parameters for heterogeneous profiles.

The two profiles (π,σ) and (ρ,τ) each have Kendall tau distance at most K between their two rankings. The rankings π and ρ are batch neighbors at budget h, as are σ and τ. The two comparisons may use different sets of at most h goods to delete.
-/

def ordinal_ef1_profile_edge {m : ℕ} (K h : ℕ) (π σ ρ τ : Equiv.Perm (Fin m)) : Prop :=
  ranking_kendall_tau π σ ≤ K ∧ ranking_kendall_tau ρ τ ≤ K ∧
  ordinal_ef1_batch_neighbors h π ρ ∧ ordinal_ef1_batch_neighbors h σ τ
