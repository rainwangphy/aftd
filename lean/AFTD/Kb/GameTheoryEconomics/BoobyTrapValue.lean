import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BoobyTrapMixedAttack
import AFTD.Kb.GameTheoryEconomics.BoobyTrapGuarantee

/-!
# booby_trap_value

Topic: combinatorial_games   Node: 10c4551d08ef

Provenance: formalization of a published result. Source: arXiv:2612.38048 Sec. 2.1 & Prop. 1

For a finite, nonempty type V with decidable equality, a simple graph G on V, and a vertex weight function w : V → ℝ, booby_trap_value G w is the supremum in ℝ over all mixed attacks σ : BoobyTrapMixedAttack G of booby_trap_guarantee w σ.
-/

/-- The unrestricted game value of the one-trap graph game on G with rewards w. -/
noncomputable def booby_trap_value {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) : ℝ := ⨆ (σ : BoobyTrapMixedAttack G), booby_trap_guarantee w σ
