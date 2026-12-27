import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BoobyTrapMixedAttack
import AFTD.Kb.GameTheoryEconomics.IsPartitionAttack
import AFTD.Kb.GameTheoryEconomics.BoobyTrapGuarantee

/-!
# booby_trap_partition_value

Topic: combinatorial_games   Node: 8f1de125e314

Provenance: formalization of a published result. Source: arXiv:2612.38048 Sec. 2.1 & Prop. 1

For a finite, nonempty type V with decidable equality, a simple graph G on V, and a real-valued vertex weight function w : V → ℝ, booby_trap_partition_value G w is defined as the supremum over all σ : BoobyTrapMixedAttack G satisfying is_partition_attack σ of booby_trap_guarantee w σ.
-/

/-- The maximum guarantee achievable by a single partition strategy on G with rewards w. -/
noncomputable def booby_trap_partition_value {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) : ℝ := ⨆ (σ : BoobyTrapMixedAttack G) (_ : is_partition_attack σ), booby_trap_guarantee w σ
