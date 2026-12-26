import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery

/-!
# ordinal_ef1_profile_lottery

Topic: fair_division   Node: 1e98936fa619

Provenance: original. Related work: arXiv:2612.18859 §2; OP-4471

A probability distribution p over allocations of m goods to two agents is a valid profile lottery for the pair of rankings (π, σ) if each good has marginal probability 1/2 for each agent and every positive-probability allocation splits the consecutive pairs 2i and 2i+1 of both π and σ.
-/

/-- A lottery on allocations of m goods to two agents that splits consecutive rank pairs of both rankings and gives equal marginals. -/
def ordinal_ef1_profile_lottery {m : ℕ} (π σ : Equiv.Perm (Fin m))
    (p : (Fin m → Fin 2) → ℝ) : Prop := ordinal_ef1_pair_lottery π p ∧ ordinal_ef1_pair_lottery σ p
