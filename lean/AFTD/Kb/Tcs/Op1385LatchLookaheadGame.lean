import AFTD.Prelude
import AFTD.Kb.Tcs.Op1385LatchLookaheadStep
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1385LatchLookaheadGame

Topic: automata   Node: 15a297b28227

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19. A four-state separation example for OP-1385, experiment 44458.

A four-state three-priority game with unrestricted priority labels, arbitrary ownership and branch payoffs, a one-way latch, and a bit announcing the next public direction.
-/

def op1385LatchLookaheadGame (owner : List Bool × (Bool × Bool) → BorelGamePlayer)
    (W : Fin 3 → Set (ℕ → Bool)) (hW : ∀ p, MeasurableSet (W p)) : PrioritizedBorelGame (Bool × Bool) 3 where
  init_state := (false,false)
  owner := owner
  edges := {e | op1385LatchLookaheadStep e.source_state e.dir e.target_state}
  edges_outgoing v q := ⟨⟨v,q,q.2,0,q⟩,⟨le_rfl,rfl⟩,rfl,rfl⟩
  winning_sets := W
  winning_measurable := hW
